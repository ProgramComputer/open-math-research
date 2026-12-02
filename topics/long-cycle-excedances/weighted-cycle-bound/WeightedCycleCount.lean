import ColorCycleCount
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.WeightedCycles
open Finset Equiv.Perm
open OpenMathResearch.LongCycleExcedances.ColorAnchor
open scoped Classical

private def cycleWeight {α : Type*} [Fintype α] (w : α → ℝ) (σ : Equiv.Perm α) (a : α) : ℝ :=
  ∑ b ∈ univ.filter (σ.SameCycle a), w b

/-- Acceptance requires at least the threshold weight in every cycle. -/
def acceptable {α : Type*} [Fintype α] (w : α → ℝ) (k : ℝ) (σ : Equiv.Perm α) : Prop :=
  ∀ a, k ≤ cycleWeight w σ a

theorem acceptable_iff {α : Type*} [Fintype α] (w : α → ℝ) (k : ℝ) (σ : Equiv.Perm α) :
    acceptable w k σ ↔ ∀ a, k ≤ ∑ b ∈ univ.filter (σ.SameCycle a), w b := Iff.rfl

private abbrev ValidPerm {α : Type*} [Fintype α] (w : α → ℝ) (k : ℝ) :=
  {σ : Equiv.Perm α // acceptable w k σ}

/-- Count acceptable permutations on the selected labels with the restricted weights. -/
def count {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℝ) (s : Finset ι) : ℕ :=
  Nat.card (ValidPerm (fun x : (↑s : Type _) => w x.val) k)

theorem count_empty {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℝ) :
    count w k (∅ : Finset ι) = 1 := by
  let : Unique (ValidPerm (fun x : (↑(∅ : Finset ι) : Type _) => w x.val) k) :=
    ⟨⟨1, fun a => isEmptyElim a⟩, fun _ => Subtype.ext (Equiv.ext fun a => isEmptyElim a)⟩
  rw [count, Nat.card_eq_fintype_card, Fintype.card_unique]

private theorem cycleWeight_subtypePerm {α : Type*} [Fintype α] (w : α → ℝ)
    (σ : Equiv.Perm α) {q : α → Prop} [Fintype (Subtype q)] {hq : ∀ x, q (σ x) ↔ q x}
    (a : Subtype q) :
    cycleWeight (fun x : Subtype q => w x.val) (σ.subtypePerm hq) a = cycleWeight w σ a.val := by
  have hmem (b : α) (hb : σ.SameCycle a.val b) : q b := by
    obtain ⟨j, rfl⟩ := hb
    let x := ((σ.subtypePerm hq)^j) a
    simpa only [x, subtypePerm_zpow, subtypePerm_apply] using x.property
  unfold cycleWeight
  apply Finset.sum_bij (fun b _ => b.val)
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb ⊢
    exact sameCycle_subtypePerm.mp hb
  · intro b _ c _ he
    exact Subtype.ext he
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb
    let c : Subtype q := ⟨b, hmem b hb⟩
    refine ⟨c, ?_, rfl⟩
    simp only [mem_filter,mem_univ,true_and]
    exact sameCycle_subtypePerm.mpr hb
  · intro b _
    rfl

private theorem cycleWeight_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (w : β → ℝ) (σ : Equiv.Perm α) (a : α) :
    cycleWeight (w ∘ e) σ a = cycleWeight w (e.permCongr σ) (e a) := by
  have hcycle (b : α) : σ.SameCycle a b ↔ (e.permCongr σ).SameCycle (e a) (e b) := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,?_⟩
      change ((e.permCongrHom σ)^j) (e a) = e b
      rw [←map_zpow,e.permCongrHom_coe,Equiv.permCongr_apply,e.symm_apply_apply,hj]
    · rintro ⟨j,hj⟩
      refine ⟨j,e.injective ?_⟩
      change ((e.permCongrHom σ)^j) (e a) = e b at hj
      rw [←map_zpow,e.permCongrHom_coe,Equiv.permCongr_apply,e.symm_apply_apply] at hj
      exact hj
  unfold cycleWeight
  apply Finset.sum_bij (fun b _ => e b)
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb ⊢
    exact (hcycle b).mp hb
  · intro b _ c _ he
    exact e.injective he
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [mem_filter,mem_univ,true_and]
    apply (hcycle _).mpr
    simpa only [e.apply_symm_apply] using hb
  · intro b _
    rfl

private theorem acceptable_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (w : β → ℝ) (k : ℝ) (σ : Equiv.Perm α) :
    acceptable (w ∘ e) k σ ↔ acceptable w k (e.permCongr σ) := by
  constructor
  · intro h b
    have hb := h (e.symm b)
    rw [cycleWeight_permCongr,e.apply_symm_apply] at hb
    exact hb
  · intro h a
    rw [cycleWeight_permCongr]
    exact h (e a)

theorem count_univ {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) (k : ℝ) :
    count w k (univ : Finset α) = Nat.card {σ : Equiv.Perm α // acceptable w k σ} := by
  let e : (↑(univ : Finset α) : Type _) ≃ α :=
    ⟨Subtype.val, fun a => ⟨a,mem_univ a⟩, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (Equiv.subtypeEquiv e.permCongr (acceptable_permCongr e w k))

private theorem acceptable_at_support {α : Type*} [Fintype α] (w : α → ℝ) (k : ℝ)
    (T : Set α) [hF : Fintype (Tᶜ : Set α)]
    (b : α) (hb : b ∈ T) (π : {σ : Equiv.Perm α // OrbitSupport σ T b}) :
    acceptable w k π.val ↔
      k ≤ ∑ x ∈ univ.filter (· ∈ T), w x ∧
      acceptable (fun x : (Tᶜ : Set α) => w x.val) k (perm_at_support T b hb π).2 := by
  have hm (x : α) : x ∈ T ↔ π.val x ∈ T :=
    (π.property x).symm.trans (sameCycle_apply_right.symm.trans (π.property (π.val x)))
  let ρ : Equiv.Perm (Tᶜ : Set α) := π.val.subtypePerm (fun x => not_congr (hm x).symm)
  have hr : (perm_at_support T b hb π).2 = ρ := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  rw [hr]
  have inside (a : α) (ha : a ∈ T) :
      cycleWeight w π.val a = ∑ x ∈ univ.filter (· ∈ T), w x := by
    apply Finset.sum_congr
    · apply Finset.ext
      intro x
      simp only [mem_filter,mem_univ,true_and]
      have hba := (π.property a).mpr ha
      exact ⟨fun hax => (π.property x).mp (hba.trans hax),
        fun hx => hba.symm.trans ((π.property x).mpr hx)⟩
    · intro x _
      rfl
  have outside (a : (Tᶜ : Set α)) :
      cycleWeight (fun x : (Tᶜ : Set α) => w x.val) ρ a = cycleWeight w π.val a.val := by
    exact @cycleWeight_subtypePerm α _ w π.val (fun x => x ∉ T) hF
      (fun x => not_congr (hm x).symm) a
  constructor
  · intro h
    refine ⟨inside b hb ▸ h b, fun a => ?_⟩
    rw [outside]
    exact h a.val
  · rintro ⟨hT,hρ⟩ a
    by_cases ha : a ∈ T
    · rw [inside a ha]
      exact hT
    · exact outside ⟨a,ha⟩ ▸ hρ ⟨a,ha⟩

private def orbitFinset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (σ : Equiv.Perm (↑s : Type _)) (a : (↑s : Type _)) : Finset ι :=
  (univ.filter (σ.SameCycle a)).map (Function.Embedding.subtype (· ∈ s))

private theorem mem_orbitFinset {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (σ : Equiv.Perm (↑s : Type _)) (a b : (↑s : Type _)) :
    b.val ∈ orbitFinset s σ a ↔ σ.SameCycle a b := by
  simp only [orbitFinset,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,he⟩
    rw [Subtype.ext (show z.val = b.val from he)] at hz
    exact hz
  · intro h
    exact ⟨b,h,rfl⟩

private theorem orbitFinset_subset {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (σ : Equiv.Perm (↑s : Type _)) (a : (↑s : Type _)) : orbitFinset s σ a ⊆ s := by
  intro b hb
  obtain ⟨z,_,rfl⟩ := mem_map.mp hb
  exact z.property

private theorem orbitFinset_eq_iff {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (ht : t ⊆ s) (σ : Equiv.Perm (↑s : Type _)) (a : (↑s : Type _)) :
    orbitFinset s σ a = t ↔ OrbitSupport σ {b : (↑s : Type _) | b.val ∈ t} a := by
  constructor
  · intro h b
    change σ.SameCycle a b ↔ b.val ∈ t
    rw [← h]
    exact (mem_orbitFinset σ a b).symm
  · intro h
    ext b
    by_cases hb : b ∈ s
    · exact (mem_orbitFinset σ a ⟨b,hb⟩).trans (h ⟨b,hb⟩)
    · exact iff_of_false (fun ho => hb (orbitFinset_subset σ a ho)) (fun ht' => hb (ht ht'))

private def eligibleSupports {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℝ) (s : Finset ι) :
    Finset (Finset ι) := s.powerset.filter (fun t => k ≤ t.sum w)

private abbrev Marked {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℝ) (s : Finset ι) :=
  (↑s : Type _) × ValidPerm (fun x : (↑s : Type _) => w x.val) k

private def markedSupport {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {k : ℝ} {s : Finset ι}
    (p : Marked w k s) : (↑(eligibleSupports w k s) : Type _) := by
  let t := orbitFinset s p.2.val p.1
  have ht : t ⊆ s := orbitFinset_subset p.2.val p.1
  refine ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht,?_⟩⟩
  have h := p.2.property p.1
  have he : cycleWeight (fun x : (↑s : Type _) => w x.val) p.2.val p.1 = t.sum w := by
    unfold cycleWeight t orbitFinset
    rw [Finset.sum_map]
    apply Finset.sum_congr
    · apply Finset.ext
      intro a
      simp only [mem_filter,mem_univ,true_and]
    · intro a _
      rfl
  exact he ▸ h

private def markInSource {ι : Type*} [DecidableEq ι] {s t : Finset ι} (ht : t ⊆ s)
    (a : (↑t : Type _)) : (↑s : Type _) := ⟨a.val,ht a.property⟩

private abbrev ValidOrbit {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℝ) {s t : Finset ι}
    (ht : t ⊆ s) (a : (↑t : Type _)) :=
  {π : {σ : Equiv.Perm (↑s : Type _) // OrbitSupport σ {b | b.val ∈ t} (markInSource ht a)} //
    acceptable (fun x : (↑s : Type _) => w x.val) k π.val}

private def markedSupportFiber {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {k : ℝ} {s : Finset ι}
    (t : (↑(eligibleSupports w k s) : Type _)) (ht : t.val ⊆ s) :
    {p : Marked w k s // markedSupport p = t} ≃
      (Σ a : (↑t.val : Type _), ValidOrbit w k ht a) := by
  have hs (p : {p : Marked w k s // markedSupport p = t}) :
      OrbitSupport p.val.2.val {b : (↑s : Type _) | b.val ∈ t.val} p.val.1 := by
    have he := congrArg Subtype.val p.property
    change orbitFinset s p.val.2.val p.val.1 = t.val at he
    exact (orbitFinset_eq_iff ht p.val.2.val p.val.1).mp he
  refine {
    toFun := fun p => ⟨⟨p.val.1.val,(hs p _).mp (SameCycle.refl _ _)⟩,
      ⟨⟨p.val.2.val,hs p⟩,p.val.2.property⟩⟩
    invFun := fun y => ⟨(markInSource ht y.1, ⟨y.2.val.val,y.2.property⟩), by
      apply Subtype.ext
      change orbitFinset s y.2.val.val (markInSource ht y.1) = t.val
      exact (orbitFinset_eq_iff ht _ _).mpr y.2.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def remainingLabelsEquiv {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    ({b : (↑s : Type _) | b.val ∈ t}ᶜ : Set (↑s : Type _)) ≃ (↑(s \ t) : Type _) :=
  ⟨fun x => ⟨x.val.val,mem_sdiff.mpr ⟨x.val.property,x.property⟩⟩,
   fun x => ⟨⟨x.val,(mem_sdiff.mp x.property).1⟩,(mem_sdiff.mp x.property).2⟩,
   fun _ => rfl, fun _ => rfl⟩

private theorem card_validOrbit {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {k : ℝ} {s t : Finset ι}
    (ht : t ⊆ s) (hw : k ≤ t.sum w) (a : (↑t : Type _)) :
    Nat.card (ValidOrbit w k ht a) = (t.card-1).factorial * count w k (s \ t) := by
  let T : Set (↑s : Type _) := {b | b.val ∈ t}
  let b := markInSource ht a
  have hb : b ∈ T := a.property
  let orbitEquiv := perm_at_support T b hb
  let wr : (Tᶜ : Set (↑s : Type _)) → ℝ := fun x => w x.val.val
  let transitivePerms := {τ : Equiv.Perm T // Transitive τ}
  let supportEquiv : ValidOrbit w k ht a ≃
      {pair : transitivePerms × Equiv.Perm (Tᶜ : Set (↑s : Type _)) // acceptable wr k pair.2} :=
    Equiv.subtypeEquiv orbitEquiv (fun σ => by
      dsimp only [wr,orbitEquiv]
      have he := acceptable_at_support (fun x : (↑s : Type _) => w x.val) k T b hb σ
      constructor
      · intro h
        exact (he.mp h).2
      · intro h
        apply he.mpr
        refine ⟨hw.trans_eq ?_,h⟩
        symm
        apply Finset.sum_bij (fun x _ => x.val)
        · intro x hx
          simpa only [mem_filter,mem_univ,true_and,T,Set.mem_ofPred_eq] using hx
        · intro x _ y _ heq
          exact Subtype.ext heq
        · intro x hx
          exact ⟨⟨x,ht hx⟩,by simpa only [mem_filter,mem_univ,true_and,T,Set.mem_ofPred_eq] using hx,rfl⟩
        · intro x _
          rfl)
  let productEquiv :
      {pair : transitivePerms × Equiv.Perm (Tᶜ : Set (↑s : Type _)) // acceptable wr k pair.2} ≃
        transitivePerms × ValidPerm wr k :=
    ⟨fun f => (f.val.1,⟨f.val.2,f.property⟩), fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let eT : T ≃ (↑t : Type _) :=
    ⟨fun x => ⟨x.val.val,x.property⟩, fun x => ⟨markInSource ht x,x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let eR := remainingLabelsEquiv s t
  have hR : Nat.card (ValidPerm wr k) = count w k (s \ t) :=
    Nat.card_congr (Equiv.subtypeEquiv eR.permCongr
      (acceptable_permCongr eR (fun x : (↑(s \ t) : Type _) => w x.val) k))
  let : Nonempty T := ⟨⟨b,hb⟩⟩
  rw [Nat.card_congr (supportEquiv.trans productEquiv),Nat.card_prod,hR]
  change Nat.card {τ : Equiv.Perm T // Transitive τ} * _ = _
  rw [card_transitive_perms,Fintype.card_congr eT,Fintype.card_coe]

/-- Count acceptable permutations with a marked label by its cycle's support. -/
theorem marked_cycle_recurrence {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {k : ℝ}
    (s : Finset ι) (hk : 0 < k) :
    s.card * count w k s =
      ∑ t ∈ s.powerset, if k ≤ t.sum w then t.card.factorial * count w k (s \ t) else 0 := by
  classical
  let blocks := eligibleSupports w k s
  have hcard : s.card * count w k s = Nat.card (Marked w k s) := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := (↑s : Type _)),Fintype.card_coe]
    rfl
  rw [hcard,Nat.card_congr (Equiv.sigmaFiberEquiv (markedSupport (w:=w) (k:=k) (s:=s))).symm,Nat.card_sigma]
  calc
    _ = ∑ t : (↑blocks : Type _), t.val.card.factorial * count w k (s \ t.val) := by
      apply Finset.sum_congr rfl
      intro t _
      obtain ⟨ht,hw⟩ := mem_filter.mp t.property
      have ht' := mem_powerset.mp ht
      have hp : 0 < t.val.card := by
        by_contra! he
        have hz : t.val = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
        rw [hz,sum_empty] at hw
        exact hk.not_ge hw
      rw [Nat.card_congr (markedSupportFiber t ht'),Nat.card_sigma]
      simp_rw [card_validOrbit w ht' hw]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,←mul_assoc]
      have hfac := Nat.factorial_succ (t.val.card-1)
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hp)] at hfac
      change t.val.card * (t.val.card-1).factorial * count w k (s \ t.val) = _
      exact congrArg (fun x : ℕ => x * count w k (s \ t.val)) hfac.symm
    _ = _ := by
      rw [Finset.sum_coe_sort blocks (fun t => t.card.factorial * count w k (s \ t))]
      exact Finset.sum_filter _ _

#print axioms count_empty
#print axioms count_univ
#print axioms marked_cycle_recurrence

end OpenMathResearch.WeightedCycles
