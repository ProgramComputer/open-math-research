import OccupationHeadBin
import OccupationHead
import OccupationPrincipal

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

private theorem twice_sum_bound (M : ℕ) (x y f : ℕ → ℝ) {L : ℝ}
    (hx : L ≤ ∑ b ∈ range (M+1),x b*y b)
    (hf : ∀ b, 2*x b*y b ≤ f b) :
    2*L ≤ ∑ b ∈ range (M+1),f b := by
  apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum]
  exact sum_le_sum (fun b _ => by simpa only [mul_assoc] using hf b)

theorem occupation_center_rows {s : Slab} {k n : ℕ} {θ : ℝ}
    (h : OccupationInstance s k n θ) (c : SlabCertificate s) (P : Finset ℤ) (a : ℤ)
    (ha : a ∈ signedHead 15) :
    let p := (occupationPole a).natAbs
    let H := headCosts s p c.q[p/2]!
    (1<p → 2*occupationOldCost k n θ P a ≤ (H.farValue:ℝ)) ∧
      2*occupationJumpCost k n θ P a ≤ (H.regularJump:ℝ) := by
  let p := (occupationPole a).natAbs
  let q := c.q[p/2]!
  let d := originalProbability k
  have hp : p ∈ centers := physical_centers a ha
  let T := occupation_slab_table s c h.cutoff h.sine h.load h.upper h.angle a hp (P.erase a) (notMem_erase a P) (n+1)
  have hq (b : ℕ) : T.coeff b=q[b]! := rfl
  obtain ⟨hK,he,heK,hx,hu,hA,_⟩ := h.constants
  have hk := h.cutoff
  have rows := occupation_head_costs (G:=scale) hK hk (by omega : 0<s.exponent) (by omega : 2*s.exponent ≤ k)
    hu.le hx h.sine h.load h.lower h.upper hA h.angle P a
  rw [←occupation_last_cast s] at rows
  obtain ⟨h₁,h₂⟩ := rows T
  simp_rw [hq] at h₁ h₂
  constructor
  · intro hp'
    have hh := occupation_head_component s p q (fun x => (x.farValue:ℝ)) (fun _ _ => Rat.cast_add ..)
    simp only [Rat.cast_zero,zero_add] at hh
    rw [hh]
    apply twice_sum_bound _ _ _ _ h₁
    intro b
    exact (occupation_head_bin_caps h q a b).2.1 hp'
  · have hh := occupation_head_component s p q (fun x => (x.regularJump:ℝ)) (fun _ _ => Rat.cast_add ..)
    simp only [Rat.cast_zero,zero_add] at hh
    rw [hh]
    apply twice_sum_bound _ _ _ _ h₂
    intro b
    exact (occupation_head_bin_caps h q a b).2.2

theorem occupation_center_principal {s : Slab} {k n : ℕ} {θ : ℝ}
    (h : OccupationInstance s k n θ) (c : SlabCertificate s) (P : Finset ℤ) :
    2*((k:ℝ)*originalProbability k n-(k:ℝ)*(principalCenteredRow k n (originalProbability k) θ P).re) ≤
      ((headCosts s 1 c.q[0]!).principal:ℝ) := by
  have hp : (occupationPole 0).natAbs ∈ centers := by decide
  let T := occupation_slab_table s c h.cutoff h.sine h.load h.upper h.angle 0 hp (P.erase 0) (notMem_erase 0 P) n
  have hq (b : ℕ) : T.coeff b=c.q[0]![b]! := rfl
  obtain ⟨hK,_,_,_,_,_,hn⟩ := h.constants
  have hpr := occupation_principal_budget hK h.cutoff (by omega : k ≤ n) h.lower h.upper
    (occupation_last_cast s).ge P T
  simp_rw [hq] at hpr
  have hh := occupation_head_component s 1 c.q[0]! (fun x => (x.principal:ℝ)) (fun _ _ => Rat.cast_add ..)
  simp only [Rat.cast_zero,zero_add] at hh
  rw [hh]
  apply twice_sum_bound _ _ _ _ hpr
  intro b
  exact (occupation_head_bin_caps h c.q[0]! 0 b).1 (by decide)

#print axioms occupation_center_rows
#print axioms occupation_center_principal
end OpenMathResearch.LongCycleExcedances
