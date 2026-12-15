import RmAv

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]

namespace RankKit
variable (D : RankKit R)

def zeroRank (i : R) : ℝ := if D.g i = 0 then 1 else 0
def hit (c : V → ℝ) (A : (V → R) → V → T → ℝ) (r : V → R) (u : V) (t : T) (v : V) : ℝ :=
  if D.before c r v u then A r v t else 0

def sel (c : V → ℝ) (A : (V → R) → V → T → ℝ) (r : V → R) (u : V) (t : T) (v : V) : ℝ :=
  if D.price c r v < c u ∧ c v * (1 - D.eps) < c u then D.hit c A r u t v else 0

def part (c : V → ℝ) (A : (V → R) → V → T → ℝ) (u : V) (t : T) (v : V) : ℝ :=
  D.av (fun r => D.sel c A r u t v)

def mass (c : V → ℝ) (A : (V → R) → V → T → ℝ) (u : V) (t : T) : ℝ :=
  ∑ v, D.part c A u t v

def capt (c : V → ℝ) (A : (V → R) → V → T → ℝ) (r : V → R) (u : V) (t : T)
    (b : V → ℝ) : ℝ := ∑ v, D.hit c A r u t v * b v

def lo (c : V → ℝ) (r : V → R) (v : V) : ℝ := c v * D.zeroRank (r v)
def bonus (c : V → ℝ) (r : V → R) (v : V) : ℝ := c v * D.g (r v)

theorem eps_pos : 0 < D.eps := by
  have h : 0 < D.K := by linarith [D.big]
  unfold eps
  positivity

theorem epsK : D.eps * D.K ≤ 1/100 := by
  have h : 0 < D.K := by linarith [D.big]
  unfold eps
  field_simp
  linarith [D.big]

theorem gnn (i : R) : 0 ≤ D.g i := by
  rcases D.atoms i with h|h <;> linarith

omit [Fintype V] in
theorem irref (c : V → ℝ) (r : V → R) (u : V) : ¬ D.before c r u u := by
  simp [before]

theorem zeronn (i : R) : 0 ≤ D.zeroRank i := by
  unfold zeroRank
  split <;> norm_num

theorem zerole (i : R) : D.zeroRank i ≤ 1 := by
  unfold zeroRank
  split <;> norm_num

theorem av_zeroRank (u : V) : D.av (fun r : V → R => D.zeroRank (r u)) = 1/20 := by
  rw [D.av_coord]
  simpa [zeroRank,mul_ite] using D.low

end RankKit
end Reuse
