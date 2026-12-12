import CapLimit
import TailNormalization
noncomputable section
namespace CapSum
open Polynomial Filter Topology

def lag (f : ℕ → ℝ) (k i : ℕ) := if i ≤ k then f (k-i) else 0

def convolution (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (279841:ℝ)*(lag f k 0) + (-24334:ℝ)*(lag f k 1) + (-47610:ℝ)*(lag f k 2) + (-8993:ℝ)*(lag f k 3) + (1495:ℝ)*(lag f k 4) + (437:ℝ)*(lag f k 5) + (-44:ℝ)*(lag f k 6) + (2:ℝ)*(lag f k 7)

private theorem convolution_coeff (p : ℝ[X]) (k : ℕ) :
    (D*p).coeff k = convolution p.coeff k := by
  have he : D*p = C (279841:ℝ) * (X^0 * p) + C (-24334:ℝ) * (X^1 * p) + C (-47610:ℝ) * (X^2 * p) + C (-8993:ℝ) * (X^3 * p) + C (1495:ℝ) * (X^4 * p) + C (437:ℝ) * (X^5 * p) + C (-44:ℝ) * (X^6 * p) + C (2:ℝ) * (X^7 * p) := by
    simp only [MarkedAggregate.den,map_neg,
      show C (279841:ℝ) = 279841 from map_natCast (C : ℝ →+* ℝ[X]) 279841,
      show C (24334:ℝ) = 24334 from map_natCast (C : ℝ →+* ℝ[X]) 24334,
      show C (47610:ℝ) = 47610 from map_natCast (C : ℝ →+* ℝ[X]) 47610,
      show C (8993:ℝ) = 8993 from map_natCast (C : ℝ →+* ℝ[X]) 8993,
      show C (1495:ℝ) = 1495 from map_natCast (C : ℝ →+* ℝ[X]) 1495,
      show C (437:ℝ) = 437 from map_natCast (C : ℝ →+* ℝ[X]) 437,
      show C (44:ℝ) = 44 from map_natCast (C : ℝ →+* ℝ[X]) 44,
      show C (2:ℝ) = 2 from map_natCast (C : ℝ →+* ℝ[X]) 2]
    ring
  rw [he]
  simp only [convolution,lag,coeff_add,coeff_C_mul,coeff_X_pow_mul']

private theorem numerator_coeff (k : ℕ) : N.coeff k =
    (17087827721671:ℝ)*(if k = 0 then 1 else 0) + (4131108827463:ℝ)*(if k = 1 then 1 else 0) + (469677578693:ℝ)*(if k = 2 then 1 else 0) + (-89868795758:ℝ)*(if k = 3 then 1 else 0) + (-22885968829:ℝ)*(if k = 4 then 1 else 0) + (1507856310:ℝ)*(if k = 5 then 1 else 0) + (-256018014:ℝ)*(if k = 6 then 1 else 0) := by
  have he : N = C (17087827721671:ℝ) * ((X:ℝ[X])^0) + C (4131108827463:ℝ) * ((X:ℝ[X])^1) + C (469677578693:ℝ) * ((X:ℝ[X])^2) + C (-89868795758:ℝ) * ((X:ℝ[X])^3) + C (-22885968829:ℝ) * ((X:ℝ[X])^4) + C (1507856310:ℝ) * ((X:ℝ[X])^5) + C (-256018014:ℝ) * ((X:ℝ[X])^6) := by
    simp only [MarkedAggregate.tailNum,map_neg,
      show C (17087827721671:ℝ) = 17087827721671 from map_natCast (C : ℝ →+* ℝ[X]) 17087827721671,
      show C (4131108827463:ℝ) = 4131108827463 from map_natCast (C : ℝ →+* ℝ[X]) 4131108827463,
      show C (469677578693:ℝ) = 469677578693 from map_natCast (C : ℝ →+* ℝ[X]) 469677578693,
      show C (89868795758:ℝ) = 89868795758 from map_natCast (C : ℝ →+* ℝ[X]) 89868795758,
      show C (22885968829:ℝ) = 22885968829 from map_natCast (C : ℝ →+* ℝ[X]) 22885968829,
      show C (1507856310:ℝ) = 1507856310 from map_natCast (C : ℝ →+* ℝ[X]) 1507856310,
      show C (256018014:ℝ) = 256018014 from map_natCast (C : ℝ →+* ℝ[X]) 256018014]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]

theorem equation (k : ℕ) :
    1022062472 * convolution aggregate k = N.coeff k := by
  have hl (i : ℕ) : Tendsto (fun n => lag (accum n).coeff k i) atTop
      (𝓝 (lag aggregate k i)) := by
    unfold lag
    split
    · apply accum_tendsto
    · exact tendsto_const_nhds
  have hc : Tendsto (fun n => 1022062472 * convolution (accum n).coeff k) atTop
      (𝓝 (1022062472 * convolution aggregate k)) := by
    unfold convolution
    have hs := ((((((((hl 0).const_mul 279841).add ((hl 1).const_mul (-24334))).add
      ((hl 2).const_mul (-47610))).add ((hl 3).const_mul (-8993))).add
      ((hl 4).const_mul 1495)).add ((hl 5).const_mul 437)).add
      ((hl 6).const_mul (-44))).add ((hl 7).const_mul 2)
    exact hs.const_mul 1022062472
  exact tendsto_nhds_unique hc (by simpa only [convolution_coeff] using convolution_limit k)

theorem actual_equations : MarkedTail.RawTailEquations aggregate := by
  split_ands
  · have h := equation 0
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 1
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 2
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 3
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 4
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 5
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · have h := equation 6
    rw [numerator_coeff] at h
    norm_num [convolution,lag] at h ⊢
    linarith
  · intro k
    have hh := equation (k+7)
    rw [numerator_coeff] at hh
    simp only [convolution,lag] at hh
    simp (disch := omega) only [if_pos, if_neg,
      show k+7-0 = k+7 by omega, show k+7-1 = k+6 by omega, show k+7-2 = k+5 by omega, show k+7-3 = k+4 by omega, show k+7-4 = k+3 by omega, show k+7-5 = k+2 by omega, show k+7-6 = k+1 by omega, show k+7-7 = k+0 by omega] at hh
    linarith

theorem actual_lower (s : ℕ) (hs : 6 ≤ s) :
    (1/20:ℝ) ≤ (101/50:ℝ)^s * ∑' i, tailValue (out i) s / 23^(i+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, s = 6+j := ⟨s-6,by omega⟩
  exact MarkedTail.raw_tail_lower aggregate actual_equations j

#print axioms actual_equations
#print axioms actual_lower
end CapSum
