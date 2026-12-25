import KClose
import KPerturb

open Polynomial Filter
open scoped Topology
namespace Threshold

/-- At odd order a radius missed by all finite histories has an entire
left neighbourhood missed by all of them. -/
private theorem block (s p : ℕ) (r : ℝ) (hr : 0 < r) (hp : Odd p)
    (h : ∀ k : ℕ, ¬ Feasible s k p r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, r - δ < t → t ≤ r → ∀ k : ℕ, ¬ Feasible s k p t := by
  obtain ⟨q,hne,hd,hw⟩ := weak_separator h
  have hw' : Weak s r q := hw
  obtain ⟨G,hG,hl,hdeg⟩ := lift_odd hr hw' (weak_lead hw' hne) hp hd
  obtain ⟨g,hgd,hz,hopen⟩ := improve hr G hG hl hdeg h
  obtain ⟨l,u,⟨hlr,hru⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
  refine ⟨r-l, sub_pos.mpr hlr, ?_⟩
  intro t hlt htr k hf
  have ht : ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, j ≤ s → 0 < cell t i j g :=
    hlu (show t ∈ Set.Ioo l u from ⟨by linarith, htr.trans_lt hru⟩)
  obtain ⟨w,hw0,hs,hm⟩ := hf
  have pos : ∃ a, 0 < w a := by
    by_contra! no
    have hzero := Finset.sum_eq_zero (s := Finset.univ) (f := w) fun a _ => le_antisymm (no a) (hw0 a)
    linarith
  obtain ⟨a,ha⟩ := pos
  have pc (b : Fin k × Fin (s+1)) := ht (b.1.val+1) (Nat.succ_pos _) b.2.val (Nat.le_of_lt_succ b.2.isLt)
  have z := hm g hgd
  rw [hz] at z
  apply (ne_of_gt _) z
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hw0 b) (pc b).le) ⟨a,Finset.mem_univ _,mul_pos ha (pc a)⟩

/-- Ketcheson's Conjecture 4.5.1, in his order-equation formulation. -/
theorem stabilization : Claim := finish block
#print axioms stabilization
end Threshold
