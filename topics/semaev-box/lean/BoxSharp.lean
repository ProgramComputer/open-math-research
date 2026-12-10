import BoxSpec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

namespace BoxShift

private def cube (m L : ℕ) : Finset (Exp m) :=
  Finset.univ.map ⟨fun x : Fin m → Fin L => fun i => (x i).val,
    fun _ _ h => funext (fun i => Fin.ext (congrFun h i))⟩

private theorem mem_cube {m L : ℕ} {x : Exp m} : x ∈ cube m L ↔ ∀ i, x i < L := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨z, _, rfl⟩ i
    exact (z i).isLt
  · intro h
    exact ⟨fun i => ⟨x i, h i⟩, Finset.mem_univ _, rfl⟩

private theorem card_cube (m L : ℕ) : (cube m L).card = L ^ m := by
  simp [cube]

private def depth {m : ℕ} (hm : 0 < m) (D : ℕ) (x : Exp m) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => x i / D)

private theorem le_depth_iff {m D : ℕ} (hm : 0 < m) (hD : 0 < D)
    (x : Exp m) (t : ℕ) : t ≤ depth hm D x ↔ ∀ i, D * t ≤ x i := by
  simp only [depth]
  constructor
  · intro h i
    have hi := (Nat.le_div_iff_mul_le hD).mp
      (h.trans (Finset.inf'_le (fun j => x j / D) (Finset.mem_univ i)))
    simpa only [Nat.mul_comm] using hi
  · intro h
    apply Finset.le_inf'
    intro i _
    apply (Nat.le_div_iff_mul_le hD).mpr
    simpa only [Nat.mul_comm] using h i

private theorem fits_cube {m D L : ℕ} (hm : 0 < m) (hD : 0 < D) :
    Fits D (cube m L) (depth hm D) := by
  intro x hx
  refine ⟨(le_depth_iff hm hD x _).mp le_rfl, ?_⟩
  intro y hy
  exact mem_cube.mpr (fun i => lt_of_le_of_lt (hy i).1 (mem_cube.mp hx i))

private theorem depth_le {m D N : ℕ} (hm : 0 < m) (hD : 0 < D)
    {x : Exp m} (hx : x ∈ cube m (D * N)) : depth hm D x ≤ N := by
  have ht := (le_depth_iff hm hD x _).mp le_rfl ⟨0, hm⟩
  have hlt := mem_cube.mp hx ⟨0, hm⟩
  exact Nat.le_of_lt ((Nat.mul_lt_mul_left hD).mp (lt_of_le_of_lt ht hlt))

private theorem level_card {m L d : ℕ} (hd : d ≤ L) :
    ((cube m L).filter (fun x => ∀ i, d ≤ x i)).card = (L - d) ^ m := by
  classical
  rw [← card_cube m (L - d)]
  refine Finset.card_bij' (fun x _ i => x i - d) (fun y _ i => y i + d) ?_ ?_ ?_ ?_
  · intro x hx
    have ⟨hx, h⟩ := Finset.mem_filter.mp hx
    exact mem_cube.mpr (fun i => by have := mem_cube.mp hx i; have := h i; omega)
  · intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨mem_cube.mpr (fun i => ?_), fun i => Nat.le_add_left _ _⟩
    have := mem_cube.mp hy i
    omega
  · intro x hx
    funext i
    exact Nat.sub_add_cancel ((Finset.mem_filter.mp hx).2 i)
  · intro y _
    funext i
    exact Nat.add_sub_cancel_right _ _

private theorem sum_depth_indicator (N t : ℕ) (ht : t ≤ N) :
    (∑ s ∈ Finset.range N, if s + 1 ≤ t then 1 else 0) = t := by
  have hfilter : (Finset.range N).filter (fun s => s + 1 ≤ t) = Finset.range t := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter (fun s => s + 1 ≤ t) (fun _ => 1), hfilter]
  simp

private theorem reversed_sum_powers (m N : ℕ) :
    (∑ t ∈ Finset.range N, (N - (t + 1)) ^ m) = ∑ t ∈ Finset.range N, t ^ m := by
  refine Finset.sum_bij' (fun t _ => N - (t + 1)) (fun t _ => N - (t + 1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro t ht; simp only [Finset.mem_range] at *; omega

private theorem budget_cube {m D : ℕ} (hm : 0 < m) (hD : 0 < D) (N : ℕ) :
    budget (cube m (D * N)) (depth hm D) =
      D ^ m * ∑ t ∈ Finset.range N, t ^ m := by
  classical
  calc
    _ = ∑ x ∈ cube m (D * N), ∑ t ∈ Finset.range N,
          if ∀ i, D * (t + 1) ≤ x i then 1 else 0 := by
        unfold budget
        apply Finset.sum_congr rfl
        intro x hx
        rw [← sum_depth_indicator N _ (depth_le hm hD hx)]
        apply Finset.sum_congr rfl
        intro t _
        simp only [le_depth_iff hm hD]
    _ = ∑ t ∈ Finset.range N, (D * N - D * (t + 1)) ^ m := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.sum_filter (s := cube m (D * N))
          (fun (x : Exp m) => ∀ i, D * (t + 1) ≤ x i) (fun _ => (1 : ℕ))]
        have htN : t + 1 ≤ N := Finset.mem_range.mp ht
        simpa using level_card (m := m) (Nat.mul_le_mul_left D htN)
    _ = D ^ m * ∑ t ∈ Finset.range N, t ^ m := by
      simp only [← Nat.mul_sub, mul_pow, ← Finset.mul_sum, reversed_sum_powers]

private theorem twice_weight_cube (m L : ℕ) :
    2 * weight (cube m L) = L ^ m * (m * (L - 1)) := by
  have hsum : (∑ x ∈ cube m L, ∑ i, (L - 1 - x i)) = weight (cube m L) := by
    unfold weight
    refine Finset.sum_bij' (fun x _ i => L - 1 - x i) (fun x _ i => L - 1 - x i)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun x hx => mem_cube.mpr (fun i => by have := mem_cube.mp hx i; omega)
    · exact fun x hx => mem_cube.mpr (fun i => by have := mem_cube.mp hx i; omega)
    · intro x hx
      funext i
      change L - 1 - (L - 1 - x i) = x i
      have := mem_cube.mp hx i
      omega
    · intro x hx
      funext i
      change L - 1 - (L - 1 - x i) = x i
      have := mem_cube.mp hx i
      omega
  calc
    _ = (∑ x ∈ cube m L, ∑ i, (L - 1 - x i)) +
          (∑ x ∈ cube m L, ∑ i, x i) := by
      change 2 * weight (cube m L) = _ + weight (cube m L)
      rw [hsum, two_mul]
    _ = ∑ x ∈ cube m L, ∑ i : Fin m, (L - 1 - x i + x i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_add_distrib]
    _ = L ^ m * (m * (L - 1)) := by
      rw [← card_cube m L]
      apply Finset.sum_const_nat
      intro x hx
      calc
        _ = Finset.univ.card * (L - 1) := by
          apply Finset.sum_const_nat
          intro i _
          have := mem_cube.mp hx i
          omega
        _ = _ := by simp

private theorem succ_pow_le (t m : ℕ) :
    (t + 1) ^ (m + 1) ≤ t ^ (m + 1) + (m + 1) * (t + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : t ^ (m + 1) ≤ (t + 1) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
    calc
      (t + 1) ^ (m + 1 + 1) = (t + 1) ^ (m + 1) * (t + 1) := pow_succ _ _
      _ ≤ (t ^ (m + 1) + (m + 1) * (t + 1) ^ m) * (t + 1) :=
        Nat.mul_le_mul_right _ ih
      _ = t ^ (m + 1 + 1) + t ^ (m + 1) + (m + 1) * (t + 1) ^ (m + 1) := by
        rw [pow_succ t (m + 1), pow_succ (t + 1) m]
        ring
      _ ≤ t ^ (m + 1 + 1) + (t + 1) ^ (m + 1) + (m + 1) * (t + 1) ^ (m + 1) :=
        Nat.add_le_add_right (Nat.add_le_add_left hp _) _
      _ = t ^ (m + 1 + 1) + (m + 1 + 1) * (t + 1) ^ (m + 1) := by ring

private theorem sum_powers_bound (m N : ℕ) :
    N ^ (m + 1) ≤
      (m + 1) * (∑ t ∈ Finset.range N, t ^ m) + (m + 1) * N ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := succ_pow_le N m
    rw [Nat.mul_add]
    omega

/-- Cubes with depth determined by their smallest coordinate approach the upper constant. -/
theorem sharp {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D) : Sharp m D := by
  intro a b hab
  have hm0 : 0 < m := by omega
  let N := 2 * b * (m + 1) + 1
  let L := D * N
  let F := L ^ m
  let M := cube m L
  let h := depth hm0 D
  have hN : 1 < N := by
    have hb : 0 < b := by omega
    have hB : 0 < 2 * b * (m + 1) := Nat.mul_pos (Nat.mul_pos (by decide) hb) (by omega)
    omega
  have hL : 1 < L := by
    have hDL : N ≤ D * N := by
      simpa using Nat.mul_le_mul_right N (show 1 ≤ D by omega)
    omega
  have hF : 0 < F := Nat.pow_pos (by omega : 0 < L)
  have hw : 2 * weight M = F * (m * (L - 1)) := twice_weight_cube m L
  have hwp : 0 < weight M := by
    have hpos : 0 < F * (m * (L - 1)) := Nat.mul_pos hF (Nat.mul_pos hm0 (by omega))
    omega
  refine ⟨M, h, fits_cube hm0 hD, hwp, ?_⟩
  have hbudget : F * N ≤ (m + 1) * budget M h + F * (m + 1) := by
    have hh := Nat.mul_le_mul_left (D ^ m) (sum_powers_bound m N)
    rw [show budget M h = D ^ m * ∑ t ∈ Finset.range N, t ^ m from budget_cube hm0 hD N]
    simp only [F, L, mul_pow, pow_succ] at *
    convert hh using 1 <;> ring
  have hstrict : a * capacity m D * N + 2 * b * (m + 1) < 2 * b * N :=
    calc
      _ < a * capacity m D * N + N := Nat.add_lt_add_left (by omega) _
      _ = (a * capacity m D + 1) * N := by ring
      _ ≤ 2 * b * N := Nat.mul_le_mul_right N (by omega)
  have hscaled := (Nat.mul_lt_mul_of_pos_left hstrict hF).trans_le
    (show F * (2 * b * N) ≤ 2 * b * ((m + 1) * budget M h + F * (m + 1)) from
      calc
        _ = (2 * b) * (F * N) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hbudget)
  have htarget : F * (a * capacity m D * N) < (2 * b) * (m + 1) * budget M h := by
    have hcancel : F * (a * capacity m D * N) + 2 * b * (F * (m + 1)) <
        (2 * b) * (m + 1) * budget M h + 2 * b * (F * (m + 1)) := by
      calc
        _ = F * (a * capacity m D * N + 2 * b * (m + 1)) := by ring
        _ < 2 * b * ((m + 1) * budget M h + F * (m + 1)) := hscaled
        _ = _ := by ring
    exact Nat.lt_of_add_lt_add_right hcancel
  have hweight : (2 * (m + 1)) * (a * weight M) ≤ F * (a * capacity m D * N) :=
    calc
      _ = a * (m + 1) * (2 * weight M) := by ring
      _ = a * (m + 1) * (F * (m * (L - 1))) := by rw [hw]
      _ ≤ a * (m + 1) * (F * (m * L)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by unfold L capacity; ring
  have hdone := hweight.trans_lt htarget
  rw [show 2 * b * (m + 1) * budget M h = (2 * (m + 1)) * (b * budget M h) by ring] at hdone
  exact Nat.lt_of_mul_lt_mul_left hdone

end BoxShift
