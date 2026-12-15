import GainStatement
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Gain.Model
variable {X U : Type} (P : Model X U)

noncomputable def H := P.S + P.B + P.a
noncomputable def q := 1 - P.a/P.H
noncomputable def Y (n : ℕ) (x : X) := P.W x + P.V n x

theorem Hpos : 0 < P.H := add_pos (add_pos P.hS P.hB) P.ha
theorem qpos : 0 < P.q := by
  rw [q, sub_pos, div_lt_iff₀ P.Hpos, one_mul, H]
  linarith only [P.hS, P.hB]
theorem qlt : P.q < 1 := sub_lt_self _ (div_pos P.ha P.Hpos)

theorem high (n : ℕ) (x : X) : P.Y n x ≤ P.H * P.sigma x := by
  unfold Y H
  linarith only [P.storage x, P.upper n x, mul_nonneg P.ha.le (P.sn x)]

theorem drop (n : ℕ) (x : X) (u : U)
    (hu : P.V (n+1) x = P.stage x u + P.V n (P.f x u)) :
    P.Y n (P.f x u) ≤ P.Y (n+1) x - P.a * P.sigma x := by
  unfold Y
  linarith only [hu, P.dissip x u]

theorem contraction (n : ℕ) (x : X) (u : U)
    (hu : P.V (n+1) x = P.stage x u + P.V n (P.f x u)) :
    P.Y n (P.f x u) ≤ P.q * P.Y (n+1) x := by
  have h := mul_le_mul_of_nonneg_left (P.high (n+1) x) (div_pos P.ha P.Hpos).le
  rw [← mul_assoc, div_mul_cancel₀ _ P.Hpos.ne'] at h
  rw [q]
  linarith only [h, P.drop n x u hu]

theorem low (n : ℕ) (x : X) : P.a * P.sigma x ≤ P.Y (n+1) x := by
  obtain ⟨u,hu⟩ := P.opt n x
  have hy : 0 ≤ P.Y n (P.f x u) := add_nonneg (P.wn _) (P.vn _ _)
  linarith only [hy, P.drop n x u hu]

/-- Compare different initial states and arbitrary residual horizons. The
coefficient of Y contracts on each copied step. Only the distance term grows. -/
theorem copy (b A : ℝ) (hb : 0 < b) (ha : 0 < A)
    (hc : ∀ x y u, P.stage x u ≤ (1+b)*P.stage y u + A*P.dist x y)
    (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n N : ℕ, m ≤ n → m ≤ N → ∀ x y : X,
      P.V (N+1) y ≤ (1+b)*P.V (n+1) x +
        (2*P.S/P.a * P.q^m)*P.Y (n+1) x + K * P.dist y x := by
  have hs := P.hS
  have he := P.ha
  have hq := P.qpos
  induction m with
  | zero =>
    refine ⟨P.S * P.F, mul_pos hs P.hF, ?_⟩
    intro n N _ _ x y
    have h := mul_le_mul_of_nonneg_left (P.low n x) (show 0 ≤ 2*P.S/P.a by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ he.ne'] at h
    rw [pow_zero, mul_one]
    linarith only [P.upper (N+1) y, mul_le_mul_of_nonneg_left (P.comp y x) hs.le,
      h, mul_nonneg (show 0 ≤ 1+b by positivity) (P.vn (n+1) x)]
  | succ m ih =>
    obtain ⟨K,hK,ih⟩ := ih
    refine ⟨A+K*P.D, add_pos ha (mul_pos hK P.hD), ?_⟩
    rintro (_|n) (_|N) hn hN x y <;> try omega
    obtain ⟨u,hu⟩ := P.opt (n+1) x
    have h := mul_le_mul_of_nonneg_left (P.contraction (n+1) x u hu)
      (show 0 ≤ 2*P.S/P.a * P.q^m by positivity)
    specialize ih n N (by omega) (by omega) (P.f x u) (P.f y u)
    rw [pow_succ, hu]
    linarith only [h, ih, hc y x u, P.test (N+1) y u,
      mul_le_mul_of_nonneg_left (P.step y x u) hK.le]

end Gain.Model
