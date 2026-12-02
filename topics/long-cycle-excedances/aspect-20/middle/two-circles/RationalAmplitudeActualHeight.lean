import RationalAmplitudeHeightRead
import IntermediateLatticeBound

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real

private theorem sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,sum_range_succ,ih]; simp

private theorem sqrt_round_radius {s : ℝ} {last : ℕ} (hs : 0 ≤ s)
    (hv : s ≤ (last:ℝ)/2) :
    numeratorRadius s ≤ fixedValue (sqrtRoundUp (radiusArgument last)) := by
  apply le_trans _ (radiusArgument_upper last)
  unfold numeratorRadius
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ hs hv 2) (pow_le_pow_left₀ pi_pos.le pi_enclosure.2 2))

/-- The positive-frequency estimate required by the trace reader. Its radius is
the actual principal radius, and the geometric cutoff comes from the initial
height endpoint. -/
def FrequencyBox (s : ℝ) (first k : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j < k → 4 ≤ first →
    ‖numeratorLogSeries s j‖ ≤
      (∑ i ∈ range (nominalFrequency first),
        poissonCoefficient (numeratorRadius s) (exp (-(first:ℝ)/2)) (1+i) j) +
      poissonCoefficient (numeratorRadius s) (exp (-(first:ℝ)/2))
        (1+nominalFrequency first) j * (1/(1-exp (-(first:ℝ)/4)))

/-- A checked trace at one height gives actual coefficient bounds throughout
the interval. The optional frequency estimate is needed precisely when the
initial checker chose to retain a Poisson vector. -/
theorem actualHeightCoefficients {inputs : HeightInputs}
    {first last c₁ : ℕ} {q qHalf : UpDyadic} {state : HeightState} {costs : List ℕ}
    (hvalid : inputs.initialValid first last c₁ q qHalf state = true)
    (htrace : HeightTrace inputs 2 state costs) {s : ℝ} {k : ℕ}
    (hk : 8 ≤ k) (hs : 0 ≤ s) (hu : (first:ℝ)/2 ≤ s) (hv : s ≤ (last:ℝ)/2)
    (hfrequency : FrequencyBox s first k) :
    numeratorRadius s ≤ fixedValue inputs.radius ∧
    ∀ j < (c₁::costs).length, j+1 < k →
      ‖numeratorLogSeries s (j+1)‖ ≤ fixedValue ((c₁::costs)[j]?.getD 0) := by
  let r := numeratorRadius s
  let u : ℝ := (first:ℝ)/2
  let v : ℝ := (last:ℝ)/2
  let c : ℝ := (piLower:ℝ)
  let ratio (i : ℕ) := sqrt ((v^2+c^2)/(v^2+((2*(i:ℝ)+1)*c)^2))
  let data : HeightRealData := ⟨(List.range 16).map ratio,
    (1+v^2/c^2)/62, ratio 15, r, exp (-u), 1/(1-exp (-u/2)),
    nominalFrequency first, 4 ≤ first⟩
  let bound (j : ℕ) := if j < k then ‖numeratorLogSeries s j‖ else 0
  have h := inputs.initial_rational_facts hvalid
  have hR : List.Forall₂ (fun x p => 0 ≤ x ∧ x ≤ fixedValue p) data.ratios inputs.ratios := by
    rw [h.2.1]
    dsimp only [data]
    generalize List.range 16 = indices
    induction indices with
    | nil => exact .nil
    | cons i indices ih =>
      exact .cons ⟨sqrt_nonneg _,ratioArgument_upper last i⟩ ih
  have hr : r ≤ fixedValue inputs.radius := by rw [h.1]; exact sqrt_round_radius hs hv
  have htailC : data.tailCoefficient ≤ fixedValue inputs.tailCoefficient := by
    rw [h.2.2.1]
    exact tailArgument_upper last
  have htail₀ : 0 ≤ data.tailRatio := sqrt_nonneg _
  have htailR : data.tailRatio ≤ fixedValue inputs.tailRatio := by
    rw [h.2.2.2.1,h.2.1]
    have hl : (((List.range 16).map (fun j => sqrtRoundUp (ratioArgument last j)))[15]?.getD 0) =
        sqrtRoundUp (ratioArgument last 15) := by
      rw [List.getElem?_map,List.getElem?_range (by decide : 15 < 16)]
      rfl
    rw [hl]
    exact ratioArgument_upper last 15
  have he : data.exponential ≤ q.value := by
    change exp (-u) ≤ q.value
    rw [show -u = (first:ℝ)*(-(1/2)) by dsimp only [u]; ring]
    exact halfPower_upper first h.2.2.2.2.1
  have hfirst : bound 1 ≤ fixedValue c₁ := by
    have hq : exp (-s) ≤ fixedValue q.toFixed :=
      ((exp_le_exp.mpr (neg_le_neg hu)).trans he).trans q.toFixed_upper
    rw [show bound 1 = ‖numeratorLogSeries s 1‖ by simp [bound,show 1 < k by omega]]
    rw [h.2.2.2.2.2.1]
    calc
      _ ≤ r*exp (-s)/(1+exp (-s)) :=
        numerator_log_linear_rectangle (le_refl r) (le_refl (exp (-s)))
      _ ≤ _ := coefficientOne_upper hr (exp_pos _).le hq
  have hstate := inputs.checked_start data hvalid hR hr (exp_pos _).le he rfl (fun _ ha => ha)
  have hfacts (ha : data.poissonAllowed) : 0 < u ∧ exp (-u/2) < 1 := by
    have hf : (4:ℝ) ≤ first := by exact_mod_cast ha
    refine ⟨by dsimp only [u]; linarith,exp_lt_one_iff.mpr ?_⟩
    dsimp only [u]
    linarith
  have hfactor₀ : data.poissonAllowed → 0 ≤ data.tailFactor := by
    intro ha
    exact div_nonneg (by norm_num) (sub_nonneg.mpr (hfacts ha).2.le)
  have hfactor (hne : state.poisson ≠ []) :
      data.tailFactor ≤ fixedValue inputs.finalFactor := by
    obtain ⟨_,hqHalf,hsmall,heq⟩ := h.2.2.2.2.2.2 hne
    have hQ : exp (-u/2) ≤ qHalf.value := by
      rw [show -u/2 = (first:ℝ)*(-(1/4)) by dsimp only [u]; ring]
      exact quarterPower_upper first hqHalf
    rw [heq]
    exact tailFactor_upper hsmall (hQ.trans qHalf.toFixed_upper)
  have hlattice (j : ℕ) (hj : 2 ≤ j) :
      bound j ≤ (2/(j:ℝ))*
        ((data.ratios.map (fun x => x^j)).sum+data.tailCoefficient*data.tailRatio^(j-2)) := by
    have hc : 0 < c := by norm_num [c,piLower]
    by_cases hk' : j < k
    · simpa only [bound,if_pos hk',data,List.map_map,Function.comp_def,sum_range_list] using
        (intermediate_numerator_lattice_box hs hv hc pi_enclosure.1 hj ratio (fun _ _ => le_rfl))
    · simp only [bound,if_neg hk',data,List.map_map,Function.comp_def,sum_range_list]
      positivity
  have hpoisson (j : ℕ) (hj : 2 ≤ j) (ha : data.poissonAllowed) :
      bound j ≤
        (∑ i ∈ range data.frequency, poissonCoefficient data.radius data.exponential (1+i) j) +
          poissonCoefficient data.radius data.exponential (1+data.frequency) j*data.tailFactor := by
    by_cases hk' : j < k
    · have he₁ : -u = -(first:ℝ)/2 := by dsimp only [u]; ring
      have he₂ : -u/2 = -(first:ℝ)/4 := by dsimp only [u]; ring
      simpa only [bound,if_pos hk',data,r,he₁,he₂] using hfrequency j hj hk' ha
    · rw [show bound j = 0 by simp [bound,hk']]
      apply add_nonneg (sum_nonneg (fun _ _ => ?_)) (mul_nonneg ?_ (hfactor₀ ha))
      all_goals
        unfold poissonCoefficient
        dsimp only [data]
        have hrpos := numeratorRadius_pos s
        positivity
  exact ⟨hr,?_⟩
  intro j hj hjk
  suffices hupper : bound (j+1) ≤ fixedValue ((c₁::costs)[j]?.getD 0) by
    simpa only [bound,if_pos hjk] using hupper
  by_cases hp : state.poisson = []
  · -- A trace with an empty initial optional vector keeps it empty at every degree.
    have start : state.Bounds { data with poissonAllowed := False } 2 := by
      exact ⟨hstate.degree_ge,hstate.lattice,hstate.tail,hstate.poisson,Or.inl hp⟩
    apply htrace.coefficients_upper (data := {data with poissonAllowed := False}) _ start hfirst j hj
    intro degree st inv
    exact inputs.advance_sound {data with poissonAllowed := False} bound hR htailC htail₀ htailR
      (numeratorRadius_pos s).le hr (fun h' => h'.elim) (fun h' => h'.elim) hlattice
      (fun _ _ h' => h'.elim) inv
  · exact htrace.coefficients_upper
      (fun degree st inv => inputs.advance_sound data bound hR htailC htail₀ htailR
        (numeratorRadius_pos s).le hr hfactor₀ (fun _ => hfactor hp) hlattice hpoisson inv)
      hstate hfirst j hj

#print axioms actualHeightCoefficients
end OpenMathResearch.LongCycleExcedances.RationalAmplitude
