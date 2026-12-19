import ExactAngleGrid

noncomputable section
namespace ExactGauge.Angle

variable {N : ℕ}

/-- The final band also includes the diagonal. Adjacent bands may share an endpoint. -/
def Band (m r : ℕ) (d : ℝ) : Prop :=
  d ≤ 1/(2:ℝ)^r ∧ (r = m ∨ 1/(2*(2:ℝ)^r) ≤ d)

lemma covers (m : ℕ) {d : ℝ} (hd : d ≤ 1) : ∃ r ≤ m, Band m r d := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, by simpa using hd, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨r, hr, h, h'⟩ := ih
    rcases h' with rfl | h'
    · by_cases ha : 1/(2*(2:ℝ)^r) ≤ d
      · exact ⟨r, Nat.le_succ _, h, Or.inr ha⟩
      · exact ⟨r+1, le_rfl, by rw [pow_succ']; exact le_of_not_ge ha, Or.inl rfl⟩
    · exact ⟨r, hr.trans (Nat.le_succ _), h, Or.inr h'⟩

lemma slopeDiff (hN : 0 < (N : ℝ)) (j l : Fin N) : |slope j - slope l| ≤ 1 := by
  have hj : 0 ≤ slope j := by unfold slope; positivity
  have hl : 0 ≤ slope l := by unfold slope; positivity
  have h1 := (abs_le.mp (slopeUnit hN j)).2
  have h2 := (abs_le.mp (slopeUnit hN l)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma bandCount (hN : 0 < (N : ℝ)) (j : Fin N) (s : Finset (Fin N))
    {A : ℝ} (hA : 0 < A) (hAN : A ≤ N)
    (hs : ∀ l ∈ s, |slope j - slope l| ≤ 1/A) :
    (s.card : ℝ) ≤ 3 * N/A := by
  have hc : (s.card : ℝ) ≤ 2/A * N + 1 := by
    apply gridCount s hN (by positivity)
    intro l hl k hk
    refine (abs_sub_le (slope l) (slope j) (slope k)).trans ?_
    rw [abs_sub_comm (slope l)]
    exact (add_le_add (hs l hl) (hs k hk)).trans (by apply le_of_eq; ring)
  refine hc.trans ?_
  field_simp
  linarith

/-- Summing over dyadic slope bands cancels one factor of angular width. -/
lemma sumBands (hN : 0 < (N : ℝ)) (j : Fin N) {m : ℕ} (hm : (2:ℝ)^m ≤ N)
    (f : Fin N → ℝ) (hf : ∀ l, 0 ≤ f l) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ l r, r ≤ m → Band m r |slope j - slope l| → f l ≤ C * (2:ℝ)^r) :
    ∑ l, f l ≤ ((m:ℝ)+1) * (3*N*C) := by
  classical
  let g (l : Fin N) (r : ℕ) := if Band m r |slope j - slope l| then f l else 0
  calc
    ∑ l, f l ≤ ∑ l, ∑ r ∈ Finset.range (m+1), g l r := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨r, hr, h⟩ := covers m (slopeDiff hN j l)
      have hg : f l = g l r := by simp [g, h]
      rw [hg]
      apply Finset.single_le_sum _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      intro a _
      dsimp [g]
      split
      · exact hf l
      · exact le_rfl
    _ = ∑ r ∈ Finset.range (m+1), ∑ l, g l r := Finset.sum_comm
    _ ≤ ∑ _r ∈ Finset.range (m+1), 3*N*C := by
      apply Finset.sum_le_sum
      intro r hr
      have hrm := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hrN := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hrm).trans hm
      let s := Finset.univ.filter (fun l : Fin N => Band m r |slope j - slope l|)
      have hc := bandCount hN j s (by positivity) hrN (fun l hl =>
        ((Finset.mem_filter.mp hl).2).1)
      calc
        ∑ l, g l r = ∑ l ∈ s, f l := (Finset.sum_filter _ _).symm
        _ ≤ ∑ _l ∈ s, C * (2:ℝ)^r :=
          Finset.sum_le_sum (fun l hl => hb l r hrm (Finset.mem_filter.mp hl).2)
        _ = (s.card : ℝ) * (C * (2:ℝ)^r) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3*N/(2:ℝ)^r * (C * (2:ℝ)^r) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 3*N*C := by field_simp
    _ = ((m:ℝ)+1) * (3*N*C) := by simp [nsmul_eq_mul]

end ExactGauge.Angle
