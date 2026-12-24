import Cut
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}


private lemma bound_count {a b : ℕ} (f g : ℕ → ℕ)
    (hr : ∀ j, j < a → f j < i → g j < b)
    (hg : ∀ j, j < a → ∀ k, k < a → g j = g k → j = k) :
    (∑ j ∈ range a, if f j < i then 1 else 0) ≤ b := by
  rw [← count_pred]
  suffices h : ((range a).filter (fun j => f j < i)).card ≤ (range b).card by
    simpa using h
  apply card_le_card_of_injOn g
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact mem_range.mpr (hr j (mem_range.mp ha) hb)
  · intro j hj k hk
    exact hg j (mem_range.mp (mem_filter.mp hj).1) k (mem_range.mp (mem_filter.mp hk).1)

def mid (N j : ℕ) : ℕ := 6 * N - 1 - j / 2

def high (N j : ℕ) : ℕ := 12 * N - 1 - 2 * j

private lemma one_edge (N x : ℕ) :
    2 * (∑ j ∈ range (4 * N), if j < x then 1 else 0) +
      (∑ j ∈ range (4 * N), if mid N j < x then 1 else 0) +
      (∑ j ∈ range (3 * N), if high N j < x then 1 else 0) ≤ 2 * x := by
  have m := bound_count (i := x) (a := 4 * N) (b := min (4 * N) x) id id
    (by simp; omega) (by simp)
  have s := bound_count (i := x) (a := 4 * N) (b := 2 * (min (6 * N) x - 4 * N))
    (mid N) (fun j => 4 * N - 1 - j) (by unfold mid; intros; omega) (by intros; omega)
  have u := bound_count (i := x) (a := 3 * N) (b := x - 6 * N)
    (high N) (fun j => 6 * N - 1 - 2 * j) (by unfold high; intros; omega) (by intros; omega)
  simp only [id_eq] at m
  omega


private lemma expense (S : Finset E) (w : E → ℕ) (N : ℕ) :
    2 * (∑ j ∈ range (4*N), (above S w j).card) +
      (∑ j ∈ range (4*N), (above S w (mid N j)).card) +
      (∑ j ∈ range (3*N), (above S w (high N j)).card) ≤ 2 * ∑ e ∈ S, w e := by
  have h := sum_le_sum (s := S) (fun e _ => one_edge N (w e))
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [above, count_pred]
  rwa [sum_comm (s := range (4*N)), sum_comm (s := range (4*N)), sum_comm (s := range (3*N))]

/-- At some small threshold, even after excluding heavy edges, the
surplus available for independent sets fits the claimed budget. -/
lemma affordable {S : Finset E} (p : 0 < N)
    (lo : ∀ j < 4*N, t ≤ (above S w j).card)
    (bo : ∀ j < 4*N, 2*t ≤ (above S w j).card + (above S w (mid N j)).card) :
    ∃ i < 3 * N, ∀ d : ℕ, t + d ≤ (above S w i).card + (above S w (high N i)).card →
        12 * N * t + 3 * N * d ≤ 2 * ∑ e ∈ S, w e := by
  let z := fun j => (above S w j).card + (above S w (high N j)).card
  have hn : (range (3*N)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image (range (3*N)) z hn
  refine ⟨a,mem_range.mp ha,fun d hd => ?_⟩
  have x := sum_le_sum (s := range (4*N)) (fun j hj => bo j (mem_range.mp hj))
  have y := sum_le_sum (s := range N) (fun j hj => lo (3*N+j) (by
    have := mem_range.mp hj
    omega))
  have u := sum_le_sum (s := range (3*N)) (fun j hj => le_trans hd (hm j hj))
  rw [sum_const_nat (m := 2*t) (fun _ _ => rfl)] at x
  rw [sum_const_nat (m := t) (fun _ _ => rfl)] at y
  rw [sum_const_nat (m := t+d) (fun _ _ => rfl)] at u
  simp only [z, sum_add_distrib, card_range] at x y u
  have b := expense S w N
  have split : (∑ j ∈ range (4*N), (above S w j).card) =
      (∑ j ∈ range (3*N), (above S w j).card) +
      (∑ j ∈ range N, (above S w (3*N+j)).card) := by
    rw [show 4*N = 3*N + N by omega, sum_range_add]
  nlinarith only [b, x, y, u, split]

end
end TriangleThreshold
