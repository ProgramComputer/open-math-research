import FourChecks
import FourIdentities
import FourLagSigns

namespace Four.Packed
open Ladder
set_option maxHeartbeats 65000000
set_option maxRecDepth 64000

def testB (p : Patch) := checkB p.u p.v p.rc p.sc p.k (2*p.k) p.w 0 105

theorem B₁ : testB p₁ = true := by decide +kernel
theorem B₂ : testB p₂ = true := by decide +kernel
theorem B₃ : testB p₃ = true := by decide +kernel
theorem B₄ : testB p₄ = true := by decide +kernel

theorem patch {x : ℝ} {p : Patch} {f : ℕ → ℝ} (hf : Rows x f) (h : p.Valid x)
    (c : allOn 7 (107*p.k) p.testD) (b : testB p) (n : ℕ) (hn : 7 ≤ n) : 0 < D f n := by
  obtain ⟨y,z,hy,hz,hu,hv,hr,hs⟩ := h.codes
  have hk := h.kpos
  refine propagate_positive (D f) (fun i => ev x (coeff p.k i)) p.k (p.r x) (p.s x)
    (by omega) h.rp h.sp (drec hf hk) ?_ ?_ ?_ n hn
  · intro j hj hj'
    exact lagB_positive hu hv hr hs (clen _ hk) hy hz j hj'
      (checkB_pos _ _ _ _ _ _ _ 0 105 j b hj hj')
  · intro i il ih
    have e := Patch.initialPos hf h i (allOn_ok c i il (by omega))
    rwa [if_pos ih] at e
  · intro i il ih
    have e := Patch.initialPos hf h i (allOn_ok c i (by omega) ih)
    rwa [if_neg (by omega : ¬ i < 7+2*p.k)] at e

theorem gap {x : ℝ} {f : ℕ → ℝ} (hf : Rows x f) (n : ℕ) (hx : 0 < x)
    (hb : x ≤ bound (n+1)) : 0 < D f n := by
  by_cases hn : n < 7
  · exact early hf hx n hn hb
  rw [bound_of_ge _ (by omega)] at hb
  have hn' : 7 ≤ n := by omega
  by_cases h₁ : x*100 ≤ 1
  · refine patch hf (p:=p₁) ?_ D₁ B₁ n hn'
    constructor <;> norm_num [p₁, Patch.r, Patch.s, ev] <;> first | positivity | linarith
  by_cases h₂ : x ≤ 4
  · refine patch hf (p:=p₂) ?_ D₂ B₂ n hn'
    constructor <;> norm_num [p₂, Patch.r, Patch.s, ev] <;> first | positivity | linarith
  by_cases h₃ : x ≤ 10
  · refine patch hf (p:=p₃) ?_ D₃ B₃ n hn'
    constructor <;> norm_num [p₃, Patch.r, Patch.s, ev] <;> first | positivity | linarith
  · refine patch hf (p:=p₄) ?_ D₄ B₄ n hn'
    have tail : 0 < -80 + x*18 := by linarith
    constructor <;> norm_num [p₄, Patch.r, Patch.s, ev] <;> first | positivity | linarith
end Four.Packed
