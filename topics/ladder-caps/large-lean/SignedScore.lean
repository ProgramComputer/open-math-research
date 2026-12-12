import SignedRows

noncomputable section
open scoped Classical

namespace SignedRows
open LadderMark Polynomial

def pull (c : ℝ) (q : Stage → ℝ) (s : Stage) : ℝ :=
  ∑ dst ∈ states, entry c (stepWeights s dst) * q dst

def score (c : ℝ) (q : Stage → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ states, envelope c n s * q s

theorem score_succ (c : ℝ) (q : Stage → ℝ) (n : ℕ) :
    score c q (n+1) = ∑ s ∈ states, envelope c n s * pull c q s := by
  simp only [score,envelope,pull,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem score_le {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (q p : Stage → ℝ)
    (h : ∀ s, q s ≤ p s) : score c q n ≤ score c p n :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (envelope_nonneg hc n s)

private theorem score_scale (c a : ℝ) (q : Stage → ℝ) (n : ℕ) :
    score c (fun s => a * q s) n = a * score c q n := by
  simp only [score,Finset.mul_sum,mul_left_comm (envelope _ _ _) a]

private theorem score_add (c : ℝ) (q p : Stage → ℝ) (n : ℕ) :
    score c (fun s => q s + p s) n = score c q n + score c p n := by
  simp [score,mul_add,Finset.sum_add_distrib]

structure Certificate (c L C : ℝ) where
  q : Stage → ℝ
  p : Stage → ℝ
  a : ℝ
  x : ℝ
  D : ℝ
  A : ℝ
  w : ℝ
  v : ℝ
  hq : ∀ s, 0 ≤ q s
  hp : ∀ s, 0 ≤ p s
  hqp : ∀ s, 0 < q s + p s
  ha : 0 ≤ a
  hx : 0 ≤ x
  hA : 0 ≤ A
  hD : 0 ≤ D
  hw : 0 ≤ w
  hv : 0 ≤ v
  start_q : score c q 0 ≤ D
  start_p : score c p 0 = 0
  step_q : ∀ s, pull c q s ≤ L * q s
  step_p : ∀ s, pull c p s ≤ a * p s + x * q s
  absorb : a * A + x * D ≤ L * A
  finish : ∀ s, entry c (finishWeights s) ≤ w * q s + v * p s
  normalize : w * D + v * A ≤ C * L

theorem Certificate.bounds {c L C : ℝ} (h : Certificate c L C)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (n : ℕ) :
    score c h.q n ≤ h.D * L^n ∧ score c h.p n ≤ h.A * L^n := by
  induction n with
  | zero => exact ⟨by simpa using h.start_q, by simpa [h.start_p] using h.hA⟩
  | succ n ih =>
    constructor
    · calc
        _ = score c (pull c h.q) n := score_succ _ _ _
        _ ≤ score c (fun s => L * h.q s) n := score_le hc n _ _ h.step_q
        _ = L * score c h.q n := score_scale _ _ _ _
        _ ≤ L * (h.D * L^n) := mul_le_mul_of_nonneg_left ih.1 hL
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ = score c (pull c h.p) n := score_succ _ _ _
        _ ≤ score c (fun s => h.a * h.p s + h.x * h.q s) n := score_le hc n _ _ h.step_p
        _ = h.a * score c h.p n + h.x * score c h.q n := by rw [score_add,score_scale,score_scale]
        _ ≤ h.a * (h.A * L^n) + h.x * (h.D * L^n) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 h.ha) (mul_le_mul_of_nonneg_left ih.1 h.hx)
        _ = (h.a * h.A + h.x * h.D) * L^n := by ring
        _ ≤ (L * h.A) * L^n := mul_le_mul_of_nonneg_right h.absorb (pow_nonneg hL _)
        _ = _ := by rw [pow_succ]; ring

theorem Certificate.bound_coeff {c L C : ℝ} (h : Certificate c L C)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (n k : ℕ) :
    |(markedU (-1 : ℝ) n).coeff k| * c^k ≤ C * L^(n+1) := by
  obtain ⟨hq,hp⟩ := h.bounds hc hL n
  calc
    _ ≤ score c (fun s => entry c (finishWeights s)) n := marked_coeff hc n k
    _ ≤ score c (fun s => h.w * h.q s + h.v * h.p s) n := score_le hc n _ _ h.finish
    _ = h.w * score c h.q n + h.v * score c h.p n := by rw [score_add,score_scale,score_scale]
    _ ≤ h.w * (h.D * L^n) + h.v * (h.A * L^n) :=
      add_le_add (mul_le_mul_of_nonneg_left hq h.hw) (mul_le_mul_of_nonneg_left hp h.hv)
    _ = (h.w * h.D + h.v * h.A) * L^n := by ring
    _ ≤ (C * L) * L^n := mul_le_mul_of_nonneg_right h.normalize (pow_nonneg hL _)
    _ = _ := by rw [pow_succ]; ring

theorem Certificate.bound_state {c L C : ℝ} (h : Certificate c L C)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (n k : ℕ) (s : Stage) :
    |(rowU (-1 : ℝ) n s).coeff k| * c^k ≤
      ((h.D + h.A) / (h.q s + h.p s)) * L^n := by
  obtain ⟨hq,hp⟩ := h.bounds hc hL n
  have hmem : s ∈ states := by simpa [states] using mem_stages s
  have hsum : envelope c n s * (h.q s+h.p s) ≤ score c (fun s => h.q s+h.p s) n :=
    Finset.single_le_sum
      (f := fun s => envelope c n s * (h.q s+h.p s))
      (fun z _ => mul_nonneg (envelope_nonneg hc n z) (add_nonneg (h.hq z) (h.hp z))) hmem
  rw [score_add] at hsum
  rw [coeff_rowU,div_mul_eq_mul_div,le_div_iff₀ (h.hqp s)]
  calc
    _ ≤ envelope c n s * (h.q s+h.p s) :=
      mul_le_mul_of_nonneg_right (row_coeff hc n k s) (add_nonneg (h.hq s) (h.hp s))
    _ ≤ score c h.q n + score c h.p n := hsum
    _ ≤ h.D * L^n + h.A * L^n := add_le_add hq hp
    _ = _ := by ring

end SignedRows
