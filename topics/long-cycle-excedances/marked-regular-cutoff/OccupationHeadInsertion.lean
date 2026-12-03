import OccupationMarkBinTick
import OccupationCutoffLoss

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

theorem occupation_center_insertion {s : Slab} {k n : ℕ} {θ : ℝ} (h : OccupationInstance s k n θ)
    (c : SlabCertificate s) (P : Finset ℤ) (a : ℤ) (ha : a ∈ signedHead 15) :
    let p := (occupationPole a).natAbs
    let H := headCosts s p c.q[p/2]!
    2*occupationInsertion k n θ a (P.erase a) ≤ (H.markedCutoff:ℝ)+(H.cutoffAtoms:ℝ) := by
  let p := (occupationPole a).natAbs
  let Q := c.q[p/2]!
  let W := (radialKernel s (p:ℤ) 1:ℝ)
  let J := gap s p s.firstLength
  let T := occupation_slab_table s c h.cutoff h.sine h.load h.upper h.angle a (physical_centers a ha)
    (P.erase a) (notMem_erase a P) (n+1-k)
  let C (b : ℕ) := if b ≤ s.lastMarked then
    occupationRegWeight (occupationLength ((s.lower:ℝ)-1) b)*occupationStar s.exponent s.minCutoff
      s.load s.upper (occupationLength ((s.lower:ℝ)-1) b-1/(s.minCutoff:ℝ)) a/(s.angle:ℝ)^2 else 0
  have hq (b : ℕ) : T.coeff b=Q[b]! := rfl
  obtain ⟨hK,he,heK,hx,hu,hA,hn⟩ := h.constants
  have hk := h.cutoff
  have hJ := occupation_star_bound he (by omega : 1 ≤ s.minCutoff) hu.le hx (g:=1-1/(s.minCutoff:ℝ))
    le_rfl (occupation_slab_tail_guard s h.geometry) a (P.erase a) (notMem_erase a P)
  have hround := occupation_star_le_gap s a s.firstLength
  have hfirst : (s.firstLength:ℝ)=1-1/(s.minCutoff:ℝ) := by simp [Slab.firstLength]
  rw [hfirst] at hround
  have hatom := h.atom_budget a (P.erase a) J (occupation_gap_nonneg ..) (hJ.trans hround)
  have hlast : ⌊5*((s.upper:ℝ)-2+1/(s.minCutoff:ℝ))⌋₊ ≤ s.last := by
    rw [occupation_last_cast]
    apply Nat.floor_le_floor
    linarith
  have hmark := occupation_marked_star_cost he (by omega : 2 ≤ s.minCutoff) heK hk (by omega : k ≤ n+1)
    hx hu.le h.sine h.load h.lower h.upper hA h.angle (occupation_slab_tail_guard s h.geometry) hlast
    a (P.erase a) (notMem_erase a P) T
  rw [←occupation_last_marked_cast s] at hmark
  simp_rw [hq] at hmark
  have hr : ‖primitiveAngularPole a θ‖^k ≤ W := (h.outer_radial a).trans (by
    simpa only [Rat.cast_one] using occupation_kernel_le_pos_tick s a 1)
  have hout := occupation_insertion_cap (by omega : 2 ≤ k) h.sine a (P.erase a) hr hmark hatom
  have hM := occupation_head_component s p Q (fun x => (x.markedCutoff:ℝ)) (fun _ _ => Rat.cast_add ..)
  have hF := occupation_head_component s p Q (fun x => (x.cutoffAtoms:ℝ)) (fun _ _ => Rat.cast_add ..)
  simp only [Rat.cast_zero,zero_add] at hM
  simp only [binCosts,Rat.cast_zero,sum_const_zero,add_zero,Rat.cast_mul,Rat.cast_ofNat] at hF
  change 2*occupationInsertion k n θ a (P.erase a) ≤ ((headCosts s p Q).markedCutoff:ℝ)+((headCosts s p Q).cutoffAtoms:ℝ)
  rw [hM,hF]
  have hmiddle : 2*W*(∑ b ∈ range (s.last+1),C b*((Q[b]!:ℝ)/scale)) ≤
      ∑ b ∈ range (s.last+1),((binCosts s p b Q).markedCutoff:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    simpa only [mul_assoc] using occupation_mark_bin_tick s a b Q
  change occupationInsertion k n θ a (P.erase a) ≤ W*((∑ b ∈ range (s.last+1),C b*((Q[b]!:ℝ)/scale))+
    (atomCost s J:ℝ)) at hout
  change _ ≤ _ + 2*W*(atomCost s J:ℝ)
  linarith only [hout,hmiddle]

#print axioms occupation_center_insertion
end OpenMathResearch.LongCycleExcedances
