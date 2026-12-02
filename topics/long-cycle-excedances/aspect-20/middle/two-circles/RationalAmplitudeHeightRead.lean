import RationalAmplitudeHeightStep
import RationalAmplitudeScalarRead
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Forall2

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude

/-- One Poisson majorant term at frequency `m` and coefficient degree `j`. -/
def poissonCoefficient (radius q : ℝ) (m j : ℕ) : ℝ :=
  radius^j*(m:ℝ)^(j-1)*q^m / (j.factorial:ℝ)

private theorem poissonCoefficient_succ (radius q : ℝ) (m j : ℕ) (hj : 1 ≤ j) :
    poissonCoefficient radius q m (j+1) =
      poissonCoefficient radius q m j * ((m:ℝ)*radius/(j+1)) := by
  have hm : (m:ℝ)^j = (m:ℝ)^(j-1)*m := by
    rw [← pow_succ]
    congr 1
    omega
  unfold poissonCoefficient
  rw [Nat.add_sub_cancel,Nat.factorial_succ,pow_succ radius,hm]
  push_cast
  have hJ : (0:ℝ) < j+1 := by positivity
  have hF : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp [hJ.ne',hF.ne']

/-- The entries bound terms starting at the stated frequency. -/
def PoissonUpper (radius q : ℝ) (degree frequency : ℕ) : List UpDyadic → Prop
  | [] => True
  | term :: terms =>
    poissonCoefficient radius q frequency degree ≤ term.value ∧
      PoissonUpper radius q degree (frequency+1) terms

/-- Relative upward rounding preserves every entry bound in a degree update. -/
theorem nextPoisson_upper {radius q : ℝ} {r degree frequency : ℕ}
    (hr₀ : 0 ≤ radius) (hr : radius ≤ fixedValue r) (hdeg : 1 ≤ degree)
    {terms : List UpDyadic} (ht : PoissonUpper radius q degree frequency terms) :
    PoissonUpper radius q (degree+1) frequency (nextPoisson r (degree+1) frequency terms) := by
  induction terms generalizing frequency with
  | nil => exact True.intro
  | cons t ts ih =>
    constructor
    · have hD : (0:ℝ) < degree+1 := by positivity
      have hmul : ((frequency:ℝ)*radius/((degree:ℝ)+1)) ≤
          ((frequency*r:ℕ):ℝ)/(((degree+1)*scale:ℕ):ℝ) := by
        unfold fixedValue at hr
        have hs : (0:ℝ) < scale := by norm_num [scale]
        have hden : (0:ℝ) < (((degree+1)*scale:ℕ):ℝ) := by push_cast; positivity
        apply (div_le_div_iff₀ hD hden).2
        have hx := (le_div_iff₀ hs).1 hr
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) frequency),
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) frequency)) hD.le]
      rw [poissonCoefficient_succ _ _ _ _ hdeg]
      exact (mul_le_mul ht.1 hmul (by positivity) t.value_nonneg).trans
        (t.mulRatio_upper _ _ (by unfold scale; positivity))
    · exact ih ht.2

/-- Each initialization entry is the degree-one Poisson contribution. -/
theorem initializePoisson_upper {radius q : ℝ} {r count frequency : ℕ}
    {up term : UpDyadic} (hr : radius ≤ fixedValue r)
    (hq₀ : 0 ≤ q) (hq : q ≤ up.value) (ht : q^frequency ≤ term.value) :
    PoissonUpper radius q 1 frequency (initializePoisson r up count term) := by
  induction count generalizing frequency term with
  | zero => exact True.intro
  | succ count ih =>
    constructor
    · have h : radius*q^frequency ≤ fixedValue r*term.value :=
        mul_le_mul hr ht (pow_nonneg hq₀ _) (fixedValue_nonneg _)
      have hceiling := term.mulRatio_upper r scale (by decide)
      simp only [poissonCoefficient,pow_one,Nat.sub_self,pow_zero,mul_one,Nat.factorial_one,
        Nat.cast_one,div_one]
      exact h.trans ((mul_comm _ _).trans_le hceiling)
    · apply ih
      rw [pow_succ]
      exact (mul_le_mul ht hq hq₀ term.value_nonneg).trans (term.mulUp_upper up)

/-- The closed sum uses the true last term only once. Its trailing multiplier
may encode a geometric series. -/
def poissonFiniteBudget (radius q : ℝ) (degree frequency : ℕ) (lastFactor : ℝ) :
    List UpDyadic → ℝ
  | [] => 0
  | [_] => poissonCoefficient radius q frequency degree*lastFactor
  | _ :: next :: rest => poissonCoefficient radius q frequency degree +
      poissonFiniteBudget radius q degree (frequency+1) lastFactor (next::rest)

theorem sumPoisson_upper {radius q lastFactor : ℝ} {degree frequency last : ℕ}
    (hl₀ : 0 ≤ lastFactor) (hl : lastFactor ≤ fixedValue last)
    {terms : List UpDyadic} (ht : PoissonUpper radius q degree frequency terms) :
    poissonFiniteBudget radius q degree frequency lastFactor terms ≤ fixedValue (sumPoisson last terms) := by
  induction terms generalizing frequency with
  | nil => simp [poissonFiniteBudget,sumPoisson,fixedValue]
  | cons t ts ih =>
    cases ts with
    | nil =>
      unfold poissonFiniteBudget sumPoisson
      have h₁ : t.value ≤ fixedValue t.toFixed := t.toFixed_upper
      have h₂ : fixedValue t.toFixed*fixedValue last ≤ fixedValue (ceilDiv (t.toFixed*last) scale) := by
        unfold fixedValue
        apply (le_div_iff₀ (by norm_num [scale])).2
        have hg := ceilDiv_real_ge (t.toFixed*last) scale (by decide)
        push_cast at hg
        calc
          _ = ((t.toFixed:ℝ)*(last:ℝ))/scale := by
            field_simp [show (scale:ℝ) ≠ 0 by norm_num [scale]]
          _ ≤ _ := hg
      exact (mul_le_mul (ht.1.trans h₁) hl hl₀ (fixedValue_nonneg _)).trans h₂
    | cons t' ts =>
      simp only [poissonFiniteBudget,sumPoisson]
      exact (add_le_add (ht.1.trans t.toFixed_upper) (ih ht.2)).trans_eq
        (by simp only [fixedValue,Nat.cast_add,add_div])

theorem nextPoisson_length (radius degree frequency : ℕ) (terms : List UpDyadic) :
    (nextPoisson radius degree frequency terms).length = terms.length := by
  induction terms generalizing frequency with
  | nil => rfl
  | cons t ts ih => simp [nextPoisson,ih]

/-- The list stores the number of true terms and supplies no values to the real
finite sum. The last represented frequency carries the tail multiplier. -/
theorem poissonFiniteBudget_eq {radius q lastFactor : ℝ} {degree frequency : ℕ}
    {terms : List UpDyadic} (ht : terms ≠ []) :
    poissonFiniteBudget radius q degree frequency lastFactor terms =
      (∑ i ∈ Finset.range (terms.length-1), poissonCoefficient radius q (frequency+i) degree) +
        poissonCoefficient radius q (frequency+(terms.length-1)) degree*lastFactor := by
  induction terms generalizing frequency with
  | nil => contradiction
  | cons t ts ih =>
    cases ts with
    | nil => simp [poissonFiniteBudget]
    | cons next rest =>
      rw [poissonFiniteBudget,ih (by simp)]
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hr : (∑ i ∈ Finset.range rest.length, poissonCoefficient radius q (frequency + 1 + i) degree) =
          ∑ i ∈ Finset.range rest.length, poissonCoefficient radius q (frequency + (i+1)) degree := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show frequency+1+i=frequency+(i+1) by omega]
      rw [hr,show frequency+1+rest.length=frequency+(rest.length+1) by omega]
      ring

private theorem fixedValue_mul_le_ceiling (a b : ℕ) :
    fixedValue a*fixedValue b ≤ fixedValue (ceilDiv (a*b) scale) := by
  unfold fixedValue
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply (le_div_iff₀ hs).2
  have hg := ceilDiv_real_ge (a*b) scale (by decide)
  push_cast at hg
  calc
    _ = (a:ℝ)*b/scale := by field_simp [hs.ne']
    _ ≤ _ := hg

private theorem fixedValue_sum_eq (xs : List ℕ) :
    fixedValue xs.sum = (xs.map fixedValue).sum := by
  induction xs with
  | nil => simp [fixedValue]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,←ih,fixedValue,Nat.cast_add,add_div]

/-- Exact odd-pole ratios and the previous lattice powers need only be ordered
coefficientwise. Upward rounding preserves that relation under the next power. -/
theorem latticePowers_next (degree : ℕ) {roots : List ℝ} {ratios powers : List ℕ}
    (hr : List.Forall₂ (fun x r => 0 ≤ x ∧ x ≤ fixedValue r) roots ratios)
    (hp : List.Forall₂ (fun x p => x^degree ≤ fixedValue p) roots powers) :
    List.Forall₂ (fun x p => x^(degree+1) ≤ fixedValue p) roots
      (List.zipWith (fun power ratio => ceilDiv (power*ratio) scale) powers ratios) := by
  induction hr generalizing powers with
  | nil =>
    cases hp
    exact List.Forall₂.nil
  | cons h hr ih =>
    cases hp with
    | cons hp₀ hp =>
      apply List.Forall₂.cons _ (ih hp)
      rw [pow_succ]
      exact (mul_le_mul hp₀ h.2 h.1 (fixedValue_nonneg _)).trans (fixedValue_mul_le_ceiling _ _)

theorem latticePower_sum {degree : ℕ} {roots : List ℝ} {powers : List ℕ}
    (h : List.Forall₂ (fun x p => x^degree ≤ fixedValue p) roots powers) :
    (roots.map (fun x => x^degree)).sum ≤ fixedValue powers.sum := by
  rw [fixedValue_sum_eq]
  induction h with
  | nil => simp
  | cons h h' ih => exact add_le_add h ih

/-- Real reading of the common lattice tail and prefactor. -/
theorem latticeCost_upper {degree tailCoefficient tailPower : ℕ}
    {roots : List ℝ} {powers : List ℕ} {tailC tailP : ℝ}
    (hdeg : 0 < degree)
    (h : List.Forall₂ (fun x p => x^degree ≤ fixedValue p) roots powers)
    (hc : tailC ≤ fixedValue tailCoefficient) (hp : tailP ≤ fixedValue tailPower)
    (hp₀ : 0 ≤ tailP) :
    (2/(degree:ℝ))*((roots.map (fun x => x^degree)).sum+tailC*tailP) ≤
      fixedValue (ceilDiv (2*(powers.sum+ceilDiv (tailCoefficient*tailPower) scale)) degree) := by
  have htail := (mul_le_mul hc hp hp₀ (fixedValue_nonneg _)).trans
    (fixedValue_mul_le_ceiling _ _)
  have htot := add_le_add (latticePower_sum h) htail
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hd : (0:ℝ) < degree := by exact_mod_cast hdeg
  have hrounded := ceilDiv_real_ge (2*(powers.sum+ceilDiv (tailCoefficient*tailPower) scale))
    degree hdeg
  unfold fixedValue at *
  push_cast at *
  apply (le_div_iff₀ hs).2
  calc
    _ ≤ (2/(degree:ℝ))*(powers.sum/scale + (ceilDiv (tailCoefficient*tailPower) scale:ℝ)/scale)*scale :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_list_sum] using htot) (by positivity)) hs.le
    _ = 2*((powers.sum:ℝ)+ceilDiv (tailCoefficient*tailPower) scale)/degree := by field_simp [hs.ne',hd.ne']
    _ ≤ _ := by simpa only [Nat.cast_list_sum] using hrounded

/-- Real parameters for the lattice and optional Poisson coefficient estimates. -/
structure HeightRealData where
  ratios : List ℝ
  tailCoefficient : ℝ
  tailRatio : ℝ
  radius : ℝ
  exponential : ℝ
  tailFactor : ℝ
  frequency : ℕ
  poissonAllowed : Prop

/-- The lattice state is indexed by the current degree. The Poisson state
has one fewer power, ready for the next multiplication. -/
structure HeightState.Bounds (data : HeightRealData) (degree : ℕ) (state : HeightState) : Prop where
  degree_ge : 2 ≤ degree
  lattice : List.Forall₂ (fun x p => x^degree ≤ fixedValue p) data.ratios state.lattice
  tail : data.tailRatio^(degree-2) ≤ fixedValue state.tailPower
  poisson : PoissonUpper data.radius data.exponential (degree-1) 1 state.poisson
  support : state.poisson = [] ∨ (data.poissonAllowed ∧ state.poisson.length = data.frequency+1)

theorem HeightState.Bounds.dropPoisson {data : HeightRealData} {degree : ℕ} {state : HeightState}
    (h : state.Bounds data degree) : state.dropPoisson.Bounds data degree :=
  ⟨h.degree_ge,h.lattice,h.tail,True.intro,Or.inl rfl⟩

private theorem latticePowers_init {roots : List ℝ} {ratios : List ℕ}
    (h : List.Forall₂ (fun x r => 0 ≤ x ∧ x ≤ fixedValue r) roots ratios) :
    List.Forall₂ (fun x p => x^2 ≤ fixedValue p) roots
      (ratios.map fun q => ceilDiv (q*q) scale) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h h' ih =>
    apply List.Forall₂.cons _ ih
    rw [pow_two]
    exact (mul_le_mul h.2 h.2 h.1 (fixedValue_nonneg _)).trans (fixedValue_mul_le_ceiling _ _)

private theorem initializePoisson_length (radius : ℕ) (q : UpDyadic) (count : ℕ) (term : UpDyadic) :
    (initializePoisson radius q count term).length = count := by
  induction count generalizing term with
  | zero => rfl
  | succ count ih => simp [initializePoisson,ih]

/-- Extract the rational inputs used by the real enclosure proofs. -/
theorem HeightInputs.initial_rational_facts (inputs : HeightInputs)
    {first last c₁ : ℕ} {q qHalf : UpDyadic} {state : HeightState}
    (h : inputs.initialValid first last c₁ q qHalf state = true) :
    inputs.radius = sqrtRoundUp (radiusArgument last) ∧
    inputs.ratios = (List.range 16).map (fun j => sqrtRoundUp (ratioArgument last j)) ∧
    inputs.tailCoefficient = roundUp ((1+(last:Rat)^2/(4*piLower^2))/62) ∧
    inputs.tailRatio = inputs.ratios[15]?.getD 0 ∧
    (1/expTaylorLower (1/2))^first ≤ q.asRat ∧
    c₁ = ceilDiv (inputs.radius*q.toFixed) (scale+q.toFixed) ∧
    (state.poisson ≠ [] → 4 ≤ first ∧
      (1/expTaylorLower (1/4))^first ≤ qHalf.asRat ∧ qHalf.toFixed < scale ∧
      inputs.finalFactor = ceilDiv (scale*scale) (scale-qHalf.toFixed)) := by
  unfold HeightInputs.initialValid at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hr,hratios⟩,hC⟩,hρ⟩,_⟩,hq⟩,hc₁⟩,hp⟩
  refine ⟨hr.2,hratios,hC,hρ,hq,hc₁,?_⟩
  intro hnonempty
  rcases hp with he | ⟨hq',hinit⟩
  · exact (hnonempty he).elim
  · exact ⟨hq'.1,hq'.2.1,hq'.2.2,hinit.1⟩

/-- The model starts at degree two, reading the lattice squares and an
optional validated degree-one Poisson vector. -/
theorem HeightInputs.checked_start (inputs : HeightInputs) (data : HeightRealData)
    {first last c₁ : ℕ} {q qHalf : UpDyadic} {state : HeightState}
    (h : inputs.initialValid first last c₁ q qHalf state = true)
    (hR : List.Forall₂ (fun x r => 0 ≤ x ∧ x ≤ fixedValue r) data.ratios inputs.ratios)
    (hr : data.radius ≤ fixedValue inputs.radius)
    (hq₀ : 0 ≤ data.exponential) (hq : data.exponential ≤ q.value)
    (hf : data.frequency = nominalFrequency first)
    (ha : state.poisson ≠ [] → 4 ≤ first → data.poissonAllowed) :
    state.Bounds data 2 := by
  unfold HeightInputs.initialValid at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,hs⟩,_⟩,_⟩,hp⟩
  have hL : List.Forall₂ (fun x p => x^2 ≤ fixedValue p) data.ratios state.lattice := by
    rw [hs.1]
    exact latticePowers_init hR
  have hT : (1:ℝ) ≤ fixedValue state.tailPower := by
    rw [hs.2]
    norm_num [fixedValue,scale]
  have hP : PoissonUpper data.radius data.exponential 1 1 state.poisson ∧
      (state.poisson = [] ∨ (data.poissonAllowed ∧ state.poisson.length = data.frequency+1)) := by
    rcases hp with he | ⟨hfst, hinit⟩
    · rw [he]
      exact ⟨True.intro,Or.inl rfl⟩
    · have hn : state.poisson ≠ [] := by
        rw [hinit.2]
        intro h
        have hl := congrArg List.length h
        rw [initializePoisson_length,List.length_nil] at hl
        omega
      rw [hinit.2]
      refine ⟨initializePoisson_upper hr hq₀ hq (by simpa using hq),?_⟩
      exact Or.inr ⟨ha hn hfst.1,by rw [initializePoisson_length,hf]⟩
  exact ⟨by omega,hL,by simpa using hT,hP.1,hP.2⟩

/-- The hypotheses can bound the same coefficient by either analytic expansion.
The numerical minimum is valid whenever the Poisson state is populated. -/
theorem HeightInputs.advance_sound (inputs : HeightInputs) (data : HeightRealData) (bound : ℕ → ℝ)
    (hR : List.Forall₂ (fun x r => 0 ≤ x ∧ x ≤ fixedValue r) data.ratios inputs.ratios)
    (htC : data.tailCoefficient ≤ fixedValue inputs.tailCoefficient)
    (htR₀ : 0 ≤ data.tailRatio) (htR : data.tailRatio ≤ fixedValue inputs.tailRatio)
    (hr₀ : 0 ≤ data.radius) (hr : data.radius ≤ fixedValue inputs.radius)
    (hf₀ : data.poissonAllowed → 0 ≤ data.tailFactor)
    (hf : data.poissonAllowed → data.tailFactor ≤ fixedValue inputs.finalFactor)
    (latticeBound : ∀ j, 2 ≤ j → bound j ≤ (2/(j:ℝ))*
      ((data.ratios.map (fun x => x^j)).sum+data.tailCoefficient*data.tailRatio^(j-2)))
    (poissonBound : ∀ j, 2 ≤ j → data.poissonAllowed → bound j ≤
      (∑ i ∈ Finset.range data.frequency, poissonCoefficient data.radius data.exponential (1+i) j) +
        poissonCoefficient data.radius data.exponential (1+data.frequency) j*data.tailFactor)
    {degree : ℕ} {state : HeightState} (h : state.Bounds data degree) :
    bound degree ≤ fixedValue (inputs.advance degree state).1 ∧
      (inputs.advance degree state).2.Bounds data (degree+1) := by
  have hj : 2 ≤ degree := h.degree_ge
  let poisson := nextPoisson inputs.radius degree 1 state.poisson
  have hlen : poisson.length = state.poisson.length := nextPoisson_length ..
  have hP : PoissonUpper data.radius data.exponential degree 1 poisson := by
    have ht := nextPoisson_upper hr₀ hr (show 1 ≤ degree-1 by omega) h.poisson
    rw [show degree-1+1=degree by omega] at ht
    exact ht
  have hL := (latticeBound degree hj).trans
    (latticeCost_upper (by omega) h.lattice htC h.tail (pow_nonneg htR₀ _))
  constructor
  · by_cases hp : poisson = []
    · simpa [HeightInputs.advance,show nextPoisson inputs.radius degree 1 state.poisson = [] from hp]
        using hL
    · obtain hnil | ⟨ha,hlen'⟩ := h.support
      · exact (hp (by simp [poisson,hnil,nextPoisson])).elim
      · have htail := poissonFiniteBudget_eq hp (radius := data.radius)
          (q := data.exponential) (degree := degree) (frequency := 1) (lastFactor := data.tailFactor)
        rw [hlen,hlen',Nat.add_sub_cancel] at htail
        have hQ : bound degree ≤ fixedValue (sumPoisson inputs.finalFactor poisson) :=
          ((poissonBound degree hj ha).trans_eq htail.symm).trans (sumPoisson_upper (hf₀ ha) (hf ha) hP)
        have hmin := le_min hL hQ
        have hm : fixedValue (min (ceilDiv (2*(state.lattice.sum+
            ceilDiv (inputs.tailCoefficient*state.tailPower) scale)) degree)
            (sumPoisson inputs.finalFactor poisson)) =
            min (fixedValue (ceilDiv (2*(state.lattice.sum+
              ceilDiv (inputs.tailCoefficient*state.tailPower) scale)) degree))
              (fixedValue (sumPoisson inputs.finalFactor poisson)) := by
          unfold fixedValue
          rw [Nat.cast_min, min_div_div_right (show 0 ≤ (scale:ℝ) by norm_num [scale])]
        simp only [HeightInputs.advance]
        change bound degree ≤ fixedValue (if poisson.isEmpty then _ else min _ _)
        have he : ¬(poisson.isEmpty = true) := by
          rw [List.isEmpty_eq_false_iff.mpr hp]
          decide
        rw [if_neg he,hm]
        exact hmin
  · refine ⟨by omega,latticePowers_next degree hR h.lattice,?_,?_,?_⟩
    · change data.tailRatio^(degree+1-2) ≤ fixedValue (ceilDiv (state.tailPower*inputs.tailRatio) scale)
      rw [show degree+1-2=degree-2+1 by omega,pow_succ]
      exact (mul_le_mul h.tail htR htR₀ (fixedValue_nonneg _)).trans (fixedValue_mul_le_ceiling _ _)
    · simpa only [Nat.add_sub_cancel,HeightInputs.advance,poisson] using hP
    · obtain hnil | ⟨ha,hlen'⟩ := h.support
      · exact Or.inl (by simp [HeightInputs.advance,hnil,nextPoisson])
      · exact Or.inr ⟨ha,hlen.trans hlen'⟩

/-- A checked shallow execution can be read under any pointwise invariant for
one degree. This allows the large closed comparisons to stay independent of
the real coefficient proof. -/
theorem HeightInputs.advanceBlock_sound (inputs : HeightInputs)
    (invariant : ℕ → HeightState → Prop) (bound : ℕ → ℝ)
    (advance_sound : ∀ degree state, invariant degree state →
      bound degree ≤ fixedValue (inputs.advance degree state).1 ∧
        invariant (degree+1) (inputs.advance degree state).2)
    {degree count : ℕ} {state : HeightState} (hs : invariant degree state) :
    (∀ j < count, bound (degree+j) ≤
      fixedValue ((inputs.advanceBlock degree count state).1[j]?.getD 0)) ∧
      invariant (degree+count) (inputs.advanceBlock degree count state).2 := by
  induction count generalizing degree state with
  | zero => exact ⟨fun j hj => by omega, by simpa [HeightInputs.advanceBlock] using hs⟩
  | succ count ih =>
    have h := advance_sound degree state hs
    have ht := ih h.2
    simp only [HeightInputs.advanceBlock]
    constructor
    · intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j =>
        rw [show degree+(j+1) = degree+1+j by omega]
        simpa only [List.getElem?_cons_succ] using ht.1 j (by omega)
    · rw [show degree+(count+1)=degree+1+count by omega]
      exact ht.2

private theorem HeightInputs.advanceBlock_length (inputs : HeightInputs) (degree count : ℕ)
    (state : HeightState) : (inputs.advanceBlock degree count state).1.length = count := by
  induction count generalizing degree state with
  | zero => rfl
  | succ count ih => simp [HeightInputs.advanceBlock,ih]

/-- Each output in a validated trace reads its original degree. The proof uses
the short block equalities by rewriting, without rerunning the ledger. -/
theorem HeightTrace.sound {inputs : HeightInputs} {data : HeightRealData} {bound : ℕ → ℝ}
    (advance_sound : ∀ degree state, state.Bounds data degree →
      bound degree ≤ fixedValue (inputs.advance degree state).1 ∧
        (inputs.advance degree state).2.Bounds data (degree+1))
    {degree : ℕ} {state : HeightState} {costs : List ℕ}
    (trace : HeightTrace inputs degree state costs) (hs : state.Bounds data degree) :
    ∀ j < costs.length, bound (degree+j) ≤ fixedValue (costs[j]?.getD 0) := by
  induction trace with
  | done => simp
  | @next d count state next headCosts tail hstep _ ih =>
    have ht := inputs.advanceBlock_sound
      (fun j s => s.Bounds data j) bound advance_sound (count := count) hs
    have hlen := inputs.advanceBlock_length d count state
    rw [hstep] at ht hlen
    change headCosts.length = count at hlen
    intro j hj
    by_cases hp : j < headCosts.length
    · rw [List.getElem?_append_left hp]
      exact ht.1 j (hlen ▸ hp)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hp)]
      have hm : j-headCosts.length < tail.length := by simp only [List.length_append] at hj; omega
      have hdeg : d+j = d+count+(j-headCosts.length) := by omega
      rw [hdeg]
      exact ih ht.2 _ hm
  | drop _ ih => exact ih hs.dropPoisson

/-- Add the separately checked first coefficient to the consecutive trace. -/
theorem HeightTrace.coefficients_upper {inputs : HeightInputs} {data : HeightRealData} {bound : ℕ → ℝ}
    (advance_sound : ∀ degree state, state.Bounds data degree →
      bound degree ≤ fixedValue (inputs.advance degree state).1 ∧
        (inputs.advance degree state).2.Bounds data (degree+1))
    {state : HeightState} {first : ℕ} {costs : List ℕ}
    (trace : HeightTrace inputs 2 state costs) (hs : state.Bounds data 2)
    (hfirst : bound 1 ≤ fixedValue first) :
    ∀ j < (first::costs).length, bound (j+1) ≤ fixedValue ((first::costs)[j]?.getD 0) := by
  intro j hj
  cases j with
  | zero => simpa using hfirst
  | succ j =>
    have hj' : j < costs.length := by simpa using hj
    rw [show j+1+1=2+j by omega]
    simpa only [List.getElem?_cons_succ] using trace.sound advance_sound hs j hj'

theorem UpDyadic.cast_asRat (term : UpDyadic) : (term.asRat:ℝ) = term.value := by
  unfold UpDyadic.asRat UpDyadic.value
  by_cases he : 0 ≤ term.exponent
  · rw [if_pos he]
    push_cast
    rw [← zpow_natCast,Int.toNat_of_nonneg he]
  · rw [if_neg he]
    have hn : 0 ≤ -term.exponent := by omega
    push_cast
    rw [← zpow_natCast,Int.toNat_of_nonneg hn,zpow_neg,div_inv_eq_mul]

private theorem exp_of_taylor_lower {x : ℝ} {t : Rat} (ht₀ : 0 < t)
    (ht : (t:ℝ) ≤ Real.exp x) (a : ℕ) {q : UpDyadic}
    (hq : (1/t)^a ≤ q.asRat) : Real.exp ((a:ℝ)*(-x)) ≤ q.value := by
  have h₀ : Real.exp (-x) ≤ 1/(t:ℝ) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast ht₀) ht
  have hv : ((1/(t:ℝ))^a) ≤ q.value := by
    have hR : (((1/t:Rat)^a:Rat):ℝ) ≤ (q.asRat:ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_one,UpDyadic.cast_asRat] using hR
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h₀ _).trans hv

open private ratTaylor_one_half ratTaylor_one_quarter from RationalAmplitudeReaders

theorem halfPower_upper (a : ℕ) {q : UpDyadic}
    (hq : (1/expTaylorLower (1/2))^a ≤ q.asRat) :
    Real.exp ((a:ℝ)*(-(1/2))) ≤ q.value := by
  have h : (expTaylorLower (1/2):ℝ) ≤ Real.exp (1/2) := by
    rw [ratTaylor_one_half]
    push_cast
    exact Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 13
  exact exp_of_taylor_lower (by decide +kernel) h a hq

theorem quarterPower_upper (a : ℕ) {q : UpDyadic}
    (hq : (1/expTaylorLower (1/4))^a ≤ q.asRat) :
    Real.exp ((a:ℝ)*(-(1/4))) ≤ q.value := by
  have h : (expTaylorLower (1/4):ℝ) ≤ Real.exp (1/4) := by
    rw [ratTaylor_one_quarter]
    push_cast
    exact Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4) 13
  exact exp_of_taylor_lower (by decide +kernel) h a hq

/-- The exact first-coefficient rounding bounds the real logistic ratio
at any height for which the exponential is bounded by the quoted value. -/
theorem coefficientOne_upper {radius q : ℝ} {r y : ℕ} (hr : radius ≤ fixedValue r)
    (hq₀ : 0 ≤ q) (hq : q ≤ fixedValue y) :
    radius*q/(1+q) ≤ fixedValue (ceilDiv (r*y) (scale+y)) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hq1 : 0 < 1+q := by positivity
  have hy1 : 0 < 1+fixedValue y := by
    have := fixedValue_nonneg y
    positivity
  have hmono : q/(1+q) ≤ fixedValue y/(1+fixedValue y) := by
    apply (div_le_div_iff₀ hq1 hy1).2
    nlinarith only [hq]
  have h₀ := mul_le_mul hr hmono (div_nonneg hq₀ hq1.le) (fixedValue_nonneg _)
  rw [← mul_div_assoc] at h₀
  apply h₀.trans
  unfold fixedValue
  apply (le_div_iff₀ hs).2
  have hc := ceilDiv_real_ge (r*y) (scale+y) (by unfold scale; positivity)
  push_cast at hc
  calc
    _ = (r:ℝ)*y/((scale:ℝ)+y) := by
      field_simp [hs.ne',show (scale:ℝ)+y ≠ 0 by positivity]
    _ ≤ _ := hc

/-- The rounded tail factor is safe for every smaller exponential ratio. -/
theorem tailFactor_upper {q : ℝ} {y : ℕ} (hy : y < scale) (hq : q ≤ fixedValue y) :
    1/(1-q) ≤ fixedValue (ceilDiv (scale*scale) (scale-y)) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hy' : (y:ℝ) < scale := by exact_mod_cast hy
  have hv : fixedValue y < 1 := (div_lt_one hs).2 hy'
  have h₀ : 1/(1-q) ≤ 1/(1-fixedValue y) :=
    one_div_le_one_div_of_le (sub_pos.mpr hv) (sub_le_sub_left hq 1)
  apply h₀.trans
  unfold fixedValue
  apply (le_div_iff₀ hs).2
  have hc := ceilDiv_real_ge (scale*scale) (scale-y) (Nat.sub_pos_of_lt hy)
  push_cast [Nat.cast_sub hy.le] at hc
  calc
    _ = (scale:ℝ)*scale/((scale:ℝ)-y) := by
      field_simp [hs.ne',ne_of_gt (sub_pos.mpr hy')]
    _ ≤ _ := hc

theorem radiusArgument_upper (last : ℕ) :
    √(((last:ℝ)/2)^2 + (piUpper:ℝ)^2) ≤ fixedValue (sqrtRoundUp (radiusArgument last)) := by
  have hc : (radiusArgument last:ℝ) = ((last:ℝ)/2)^2+(piUpper:ℝ)^2 := by
    unfold radiusArgument
    push_cast
    ring
  rw [←hc]
  apply sqrtRoundUp_upper
  unfold radiusArgument
  positivity

theorem ratioArgument_upper (last j : ℕ) :
    √((((last:ℝ)/2)^2+(piLower:ℝ)^2)/
      (((last:ℝ)/2)^2+((2*(j:ℝ)+1)*(piLower:ℝ))^2)) ≤
      fixedValue (sqrtRoundUp (ratioArgument last j)) := by
  have hc : (ratioArgument last j:ℝ) =
      (((last:ℝ)/2)^2+(piLower:ℝ)^2)/
        (((last:ℝ)/2)^2+((2*(j:ℝ)+1)*(piLower:ℝ))^2) := by
    unfold ratioArgument
    push_cast
    congr 1 <;> ring
  rw [←hc]
  apply sqrtRoundUp_upper
  unfold ratioArgument
  positivity

theorem tailArgument_upper (last : ℕ) :
    (1+((last:ℝ)/2)^2/(piLower:ℝ)^2)/62 ≤
      fixedValue (roundUp ((1+(last:Rat)^2/(4*piLower^2))/62)) := by
  let c : Rat := (1+(last:Rat)^2/(4*piLower^2))/62
  have hc : (c:ℝ) = (1+((last:ℝ)/2)^2/(piLower:ℝ)^2)/62 := by
    unfold c
    push_cast
    rw [div_pow]
    norm_num
    ring
  rw [←hc]
  apply roundUp_upper
  unfold c
  positivity

#print axioms radiusArgument_upper
#print axioms ratioArgument_upper
#print axioms tailArgument_upper
#print axioms HeightTrace.coefficients_upper
#print axioms HeightInputs.initial_rational_facts
#print axioms halfPower_upper
#print axioms quarterPower_upper
#print axioms coefficientOne_upper
#print axioms tailFactor_upper
#print axioms initializePoisson_upper
#print axioms latticePowers_next
#print axioms latticeCost_upper
#print axioms HeightInputs.advanceBlock_sound
#print axioms HeightInputs.advance_sound
#print axioms HeightInputs.checked_start
#print axioms HeightTrace.sound
#print axioms nextPoisson_upper
#print axioms sumPoisson_upper
end OpenMathResearch.LongCycleExcedances.RationalAmplitude
