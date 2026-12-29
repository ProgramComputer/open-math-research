import Duration

namespace ECT
noncomputable section
open Kind
variable {n i q : ℕ}

/-- Processor i mod m receives triple i in round i / m. -/
def roundStart (n r : ℕ) : ℝ := 1355 * (n:ℝ)^2 * r

def serial (n : ℕ) : Plan := fun i j =>
  let t := roundStart n (i / (25*n))
  let start := match j with
    | A => t
    | B => t + 441*(n:ℝ)^2
    | C => t + 730*(n:ℝ)^2
  ⟨start, {i % (25*n)}⟩

lemma serial_ok (hn : 0 < n) (i : ℕ) (j : Kind) :
    (serial n i j).valid n := by
  refine ⟨?_, ⟨i % (25*n), Finset.mem_singleton_self _⟩, ?_⟩
  · cases j <;> simp only [serial, roundStart] <;> positivity
  · simpa only [serial, Finset.singleton_subset_iff, Finset.mem_range] using
      Nat.mod_lt i (show 0 < 25*n by omega)

lemma serial_left (n i : ℕ) (j : Kind) :
    roundStart n (i/(25*n)) ≤ (serial n i j).start := by
  cases j <;> simp only [serial] <;> nlinarith [sq_nonneg (n:ℝ)]

lemma serial_last (n i : ℕ) :
    (serial n i C).finish n C = roundStart n (i/(25*n)+1) := by
  simp only [Slot.finish, serial, Slot.width, roundStart, Nat.cast_add,
    Nat.cast_one, Finset.card_singleton, load, div_one]
  ring

lemma serial_right (n i : ℕ) (j : Kind) :
    (serial n i j).finish n j ≤ roundStart n (i/(25*n)+1) := by
  rw [← serial_last]
  cases j <;> simp only [Slot.finish, serial, Slot.width, Nat.cast_one,
    Finset.card_singleton, load, div_one] <;> nlinarith [sq_nonneg (n:ℝ)]

lemma round_mono (n : ℕ) {x y : ℕ} (h : x ≤ y) : roundStart n x ≤ roundStart n y := by
  unfold roundStart
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

lemma serial_feasible (hn : 0 < n) (l : ℕ) : Feasible n l (serial n) := by
  intro i _ j
  refine ⟨serial_ok hn i j, ?_, ?_, ?_⟩
  · intro r hr k
    by_cases he : r % (25*n) = i % (25*n)
    · left
      have hle : r/(25*n) < i/(25*n) := by
        have h : r/(25*n) ≤ i/(25*n) := Nat.div_le_div_right hr.le
        by_contra! hf
        have hd := le_antisymm h hf
        have h1 := Nat.div_add_mod r (25*n)
        rw [he, hd, Nat.div_add_mod] at h1
        omega
      exact (serial_right n r k).trans ((round_mono n hle).trans (serial_left n i j))
    · right; right
      exact Finset.disjoint_singleton.mpr he
  · intro h
    left
    cases j
    · exact (h rfl).elim
    all_goals
      simp only [serial, Slot.finish, Slot.width, load, Finset.card_singleton, Nat.cast_one, div_one]
      nlinarith [sq_nonneg (n:ℝ)]
  · intro h
    left
    subst j
    simp only [serial, Slot.finish, Slot.width, load, Finset.card_singleton, Nat.cast_one, div_one]
    linarith

theorem offline (hn : 0 < n) (hq : 0 < q) :
    Makespan n (q*(25*n)) (serial n) (1355*(n:ℝ)^2*q) := by
  have hm : 0 < 25*n := by omega
  constructor
  · intro i hi j
    have hd := (Nat.div_lt_iff_lt_mul hm).mpr hi
    exact (serial_right n i j).trans (round_mono n hd)
  · refine ⟨(q-1)*(25*n), Nat.mul_lt_mul_of_pos_right (by omega) hm, C, ?_⟩
    rw [serial_last, Nat.mul_div_cancel _ hm, Nat.sub_add_cancel hq]
    rfl

end
end ECT
