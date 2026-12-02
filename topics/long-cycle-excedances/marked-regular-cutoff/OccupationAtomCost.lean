import OccupationMarkedBin

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- At cutoff degree the mass of the actual primitive is the pole star
divided by the true angular load. The first factor keeps this load even if
the coarse lower bound for it is rounded down. -/
theorem occupation_atom_mass {n k K e : ℕ} (he : 3 ≤ e) (hK : 2 ≤ K) (heK : 2*e+1 ≤ K)
    (hKk : K ≤ k) {x u θ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hS : 0 < sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hX : (n:ℝ) ≤ x*(k:ℝ))
    (a : ℤ) (S : Finset ℤ) {J : ℝ}
    (hJ : (∑ q ∈ S, occupationKernel e u x (1-1/(K:ℝ)) (primitiveOddNumber q) /
      |primitiveOddNumber q-primitiveOddNumber a|) ≤ J) :
    (∑ q ∈ S, ‖PowerSeries.coeff k (occupiedPrimitive k (cos θ) (sin θ) a q)‖) ≤ J/((k:ℝ)*sin θ) := by
  have hk : 2 ≤ k := hK.trans hKk
  have hd := originalProbability_spec hk
  have hks : 0 < (k:ℝ)*sin θ := mul_pos (Nat.cast_pos.mpr (by omega)) hS
  apply le_trans _ (div_le_div_of_nonneg_right hJ hks.le)
  rw [sum_div]
  apply sum_le_sum
  intro q _
  have hr := occupation_mark_radial (by omega : 0 < e) heK hKk hx hu hS hload hX
    (le_refl (1:ℝ)) (s:=k) (by simp) q
  rw [occupation_primitive_identity hd (by omega) (le_refl k) hS a q,hd.numeratorDiff_at_cutoff (by omega),
    abs_of_nonneg (by positivity)]
  apply (show _ = (‖primitiveAngularPole q θ‖^(k-1)/|primitiveOddNumber q-primitiveOddNumber a|)/
    ((k:ℝ)*sin θ) by ring).le.trans
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (abs_nonneg _)) hks.le

/-- One atom pays the outside inverse sine with the variance bound. The
remaining h-1 distinct factors use the rounded angular floor. -/
theorem occupation_atom_power {n k h : ℕ} (hk : 0 < k) (hh : 0 < h) {z x u A J : ℝ}
    (hz : 0 < z) (hx : 0 < x) (hu : 0 < u) (hA : 0 < A) (hs : A ≤ (k:ℝ)*z)
    (hload : u ≤ (n:ℝ)*z^2) (hX : (n:ℝ) ≤ x*(k:ℝ)) (hJ : 0 ≤ J) :
    (1/z)*((J/((k:ℝ)*z))^h/(h.factorial:ℝ)) ≤ x/u*J*(J/A)^(h-1)/(h.factorial:ℝ) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hcap : (1/z)*(J/((k:ℝ)*z)) ≤ x/u*J := by
    have hx' : u ≤ (x*(k:ℝ))*z^2 := hload.trans (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
    have hr : 1/((k:ℝ)*z^2) ≤ x/u := by
      apply (div_le_div_iff₀ (by positivity) hu).mpr
      linarith only [hx']
    exact (show (1/z)*(J/((k:ℝ)*z))=(1/((k:ℝ)*z^2))*J by ring).le.trans
      (mul_le_mul_of_nonneg_right hr hJ)
  have hp := pow_le_pow_left₀ (div_nonneg hJ (by positivity)) (div_le_div_of_nonneg_left hJ hA hs) (h-1)
  rw [show h=(h-1)+1 by omega] at ⊢
  simp only [Nat.add_sub_cancel,pow_succ]
  apply (show _ = ((1/z)*(J/((k:ℝ)*z)))*(J/((k:ℝ)*z))^(h-1)/(((h-1)+1).factorial:ℝ) by ring).le.trans
  exact div_le_div_of_nonneg_right (mul_le_mul hcap hp (by positivity) (by positivity)) (by positivity)

/-- A norm bound for the portion of the insertion made solely of atoms.
The degree condition is handled by support before any estimate. -/
theorem occupation_all_atoms {n k N : ℕ} (hk : 0 < k) {x u A θ J B : ℝ}
    (hS : 0 < sin θ) (hx : 0 < x) (hu : 0 < u) (hA : 0 < A) (hs : A ≤ (k:ℝ)*sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hX : (n:ℝ) ≤ x*(k:ℝ)) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hN : 0 < N) (a : ℤ) (S : Finset ℤ)
    (hcoef : (∑ q ∈ S, ‖PowerSeries.coeff k (occupiedPrimitive k (cos θ) (sin θ) a q)‖) ≤ J/((k:ℝ)*sin θ))
    (hbudget : ∀ h : ℕ, N=h*k → x/u*J*(J/A)^(h-1)/(h.factorial:ℝ) ≤ B) :
    (1/sin θ)*‖PowerSeries.coeff N (∏ q ∈ S, cutoffAtomFactor k (occupiedPrimitive k (cos θ) (sin θ) a q))‖ ≤ B := by
  let c (q : ℤ) := PowerSeries.coeff k (occupiedPrimitive k (cos θ) (sin θ) a q)
  by_cases h : k ∣ N
  · obtain ⟨j,hj⟩ := h
    have hNj : N=j*k := by rw [hj,Nat.mul_comm]
    have hjp : 0 < j := Nat.pos_of_ne_zero (by
      intro he
      rw [he,Nat.zero_mul] at hNj
      omega)
    have ham := cutoff_atoms_factorial S hk c j
    rw [←hNj] at ham
    have hupp := div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hcoef j)
      (Nat.cast_nonneg (α:=ℝ) j.factorial)
    exact (mul_le_mul_of_nonneg_left (ham.trans hupp) (one_div_pos.mpr hS).le).trans
      ((occupation_atom_power hk hjp hS hx hu hA hs hload hX hJ).trans (hbudget j hNj))
  · have hz := cutoff_atoms_supported S k c N h
    change (1/sin θ)*‖PowerSeries.coeff N (∏ q ∈ S, (1+PowerSeries.monomial k (c q)))‖ ≤ B
    rw [hz,norm_zero,mul_zero]
    exact hB

#print axioms occupation_atom_mass
#print axioms occupation_atom_power
#print axioms occupation_all_atoms
end OpenMathResearch.LongCycleExcedances
