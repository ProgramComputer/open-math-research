import OracleBasic

/-! Tie breaking that works also when the quadratic penalty vanishes.
Among all maximizers choose one giving the first unrevealed coordinate
as much mass as possible. A single transfer then rules out a later weight. -/
noncomputable section
namespace Inexact
open scoped RealInnerProductSpace

variable {d N : ℕ} {e : Fin (N+1) ↪ Fin d} {a b t : ℕ → ℝ} {x₀ x : E d}
  {k j : Fin (N+1)} {u : Fin (N+1) → ℝ}

def moved (u : Fin (N+1) → ℝ) (k j i : Fin (N+1)) :=
  u i + (if i = k then u j else 0) - (if i = j then u j else 0)

lemma moved_mem (hu : u ∈ simplex N) (h : k ≠ j) : moved u k j ∈ simplex N := by
  constructor
  · intro i
    by_cases hi : i = j
    · subst i
      simp [moved, Ne.symm h]
    · simp only [moved, if_neg hi, sub_zero]
      split
      · exact add_nonneg (hu.1 i) (hu.1 j)
      · exact add_nonneg (hu.1 i) le_rfl
  · simpa [moved, Finset.sum_sub_distrib, Finset.sum_add_distrib] using hu.2

lemma two_changes (F : Fin (N+1) → ℝ → ℝ) (h : k ≠ j) :
    (∑ i, F i (moved u k j i)) = (∑ i, F i (u i)) +
      (F k (u k + u j) - F k (u k)) + (F j 0 - F j (u j)) := by
  have point (i : Fin (N+1)) :
      F i (moved u k j i) = F i (u i) +
        (if i = k then F k (u k + u j) - F k (u k) else 0) +
        (if i = j then F j 0 - F j (u j) else 0) := by
    by_cases hi : i = k
    · subst i
      simp [moved,h]
    by_cases hj : i = j
    · subst i
      simp [moved,Ne.symm h]
    simp [moved,hi,hj]
  simp_rw [point]
  simp [Finset.sum_add_distrib]

lemma moved_ge (hu : u ∈ simplex N) (hkj : k < j)
    (hxk : (x-x₀) (e k) = 0) (hxj : (x-x₀) (e j) = 0)
    (ht : ∀ i, 0 ≤ t i) (hgap : ∀ i, t i ≤ b i - b (i+1)) :
    phi e a b t x₀ x u ≤ phi e a b t x₀ x (moved u k j) := by
  have hm : Antitone b := antitone_nat_of_succ_le fun i => by linarith [hgap i, ht i]
  have hb : t k ≤ b k.val - b j.val := by
    have hle : k.val + 1 ≤ j.val := hkj
    linarith [hm hle, hgap k.val]
  have hs := simplex_le_one (moved_mem hu hkj.ne) k
  simp only [moved, if_pos rfl, if_neg hkj.ne, sub_zero] at hs
  have hc : t k.val * (u k + u j/2) ≤ b k.val - b j.val :=
    (mul_le_of_le_one_right (ht k.val) (by linarith [hu.1 j])).trans hb
  let F (i : Fin (N+1)) (r : ℝ) :=
    (a i.val * (x-x₀) (e i) + b i.val)*r - t i.val / 2 * r^2
  change (∑ i, F i (u i)) ≤ ∑ i, F i (moved u k j i)
  rw [two_changes F hkj.ne]
  dsimp only [F]
  rw [hxk,hxj]
  linarith only [mul_le_mul_of_nonneg_right hc (hu.1 j), mul_nonneg (ht j.val) (sq_nonneg (u j))]

/-- If all coordinates from k onward are still at their initial values, a maximizing
vector can be chosen to have no mass strictly past k. -/
lemma supported (hx : ∀ j, k ≤ j → (x-x₀) (e j) = 0)
    (a : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (hgap : ∀ i, t i ≤ b i - b (i+1)) :
    ∃ u ∈ simplex N, phi e a b t x₀ x u = value e a b t x₀ x ∧
      ∀ j, k < j → u j = 0 := by
  let S := simplex N ∩ {u | phi e a b t x₀ x u = value e a b t x₀ x}
  have hc : IsCompact S := (simplex_compact N).inter_right
    (isClosed_eq (phi_continuous _ _ _ _ _ _) continuous_const)
  obtain ⟨v,hv,he⟩ := exists_maximizer e a b t x₀ x
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨v,hv,he⟩ (continuous_apply k).continuousOn
  refine ⟨u, hu.1, hu.2, ?_⟩
  intro j hj
  have h₁ := moved_mem hu.1 hj.ne
  have h₂ : moved u k j ∈ S := by
    refine ⟨h₁, le_antisymm (phi_le_value h₁) ?_⟩
    exact (show phi e a b t x₀ x u = _ from hu.2).ge.trans
      (moved_ge hu.1 hj (hx k le_rfl) (hx j hj.le) ht hgap)
  have h₃ : moved u k j k ≤ u k := hmax h₂
  simp only [moved, if_pos rfl, if_neg hj.ne, sub_zero] at h₃
  linarith [hu.1.1 j]

lemma slope_coord (e : Fin (N+1) ↪ Fin d) (a : ℕ → ℝ) (u : Fin (N+1) → ℝ)
    (i : Fin (N+1)) : slope e a u (e i) = a i.val * u i := by
  have h := slope_inner e a u (EuclideanSpace.single (e i) 1)
  simpa [EuclideanSpace.inner_single_right, PiLp.single_apply, e.injective.eq_iff,
    mul_ite] using h

def Tail (e : Fin (N+1) ↪ Fin d) (z : E d) (n : ℕ) : Prop :=
  ∀ i : Fin (N+1), n ≤ i.val → z (e i) = 0

lemma select_oracle (e : Fin (N+1) ↪ Fin d) (x₀ x : E d) (a : ℕ → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hgap : ∀ i, t i ≤ b i - b (i+1)) :
    ∃ z, Subgrad (value e a b t x₀) x z ∧
      ∀ n, Tail e (x-x₀) n → Tail e z (n+1) := by
  classical
  have hex : ∃ n, Tail e (x-x₀) n := ⟨N+1, fun i hi => by omega⟩
  let r := Nat.find hex
  have hr : Tail e (x-x₀) r := Nat.find_spec hex
  by_cases h : r < N+1
  · let k : Fin (N+1) := ⟨r,h⟩
    obtain ⟨u,hu,he,hzero⟩ := supported (k := k) (e := e) (x := x) (x₀ := x₀)
      (fun j hj => hr j hj) a ht hgap
    refine ⟨_,slope_subgrad hu he, ?_⟩
    intro n hn i hi
    have hle : r ≤ n := Nat.find_min' hex hn
    have hki : k < i := show r < i.val by omega
    rw [slope_coord,hzero i hki,mul_zero]
  · obtain ⟨u,hu,he⟩ := exists_maximizer e a b t x₀ x
    refine ⟨_,slope_subgrad hu he, ?_⟩
    intro n hn i hi
    have hle : r ≤ n := Nat.find_min' hex hn
    omega

end Inexact
