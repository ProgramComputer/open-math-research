import ScalarRules

/-! Convexity and forward transport of prediction differences. -/
namespace Gossip

lemma added {n : ℕ} {x z : ℝ} (hx : |x| ≤ n) (hz : |z| ≤ 1) :
    |x+z| ≤ ((n+1:ℕ):ℝ) := by
  rw [Nat.cast_succ]
  exact (abs_add_le _ _).trans (add_le_add hx hz)

lemma fp {n : ℕ} {x : ℝ} (hx : |x| ≤ n) : |x+1| ≤ ((n+1:ℕ):ℝ) :=
  added hx (by simp)

lemma fm {n : ℕ} {x : ℝ} (hx : |x| ≤ n) : |x-1| ≤ ((n+1:ℕ):ℝ) := by
  rw [sub_eq_add_neg]
  exact added hx (by simp)

theorem F_convex (n : ℕ) : ConvexOn ℝ (Set.Icc (-(n:ℝ)) n) (F n) := by
  let D := Set.Icc (-(n:ℝ)) (n:ℝ)
  have logF (x : ℝ) (hx : x ∈ D) :
      Real.log (F n x) = Real.log (2^n : ℝ) +
        Real.log (Real.Gamma (((n:ℝ)+1+x)/2)) +
        Real.log (Real.Gamma (((n:ℝ)+1-x)/2)) - Real.log (Real.pi * n.factorial) := by
    have a := Real.Gamma_pos_of_pos (show 0 < ((n:ℝ)+1+x)/2 by linarith [hx.1])
    have b := Real.Gamma_pos_of_pos (show 0 < ((n:ℝ)+1-x)/2 by linarith [hx.2])
    unfold F
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) b.ne',
      Real.log_mul (by positivity) a.ne']
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a*x+b*y ∈ D := (convex_Icc _ _) hx hy ha hb hab
  have l := Real.convexOn_log_Gamma.2 (x := ((n:ℝ)+1+x)/2) (y := ((n:ℝ)+1+y)/2)
    (show 0 < ((n:ℝ)+1+x)/2 by linarith [hx.1])
    (show 0 < ((n:ℝ)+1+y)/2 by linarith [hy.1]) ha hb hab
  have r := Real.convexOn_log_Gamma.2 (x := ((n:ℝ)+1-x)/2) (y := ((n:ℝ)+1-y)/2)
    (show 0 < ((n:ℝ)+1-x)/2 by linarith [hx.2])
    (show 0 < ((n:ℝ)+1-y)/2 by linarith [hy.2]) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at l r ⊢
  rw [show a * (((n:ℝ)+1+x)/2) + b * (((n:ℝ)+1+y)/2) =
    ((n:ℝ)+1+(a*x+b*y))/2 by linarith only [congrArg (fun q : ℝ => q*((n:ℝ)+1)) hab]] at l
  rw [show a * (((n:ℝ)+1-x)/2) + b * (((n:ℝ)+1-y)/2) =
    ((n:ℝ)+1-(a*x+b*y))/2 by linarith only [congrArg (fun q : ℝ => q*((n:ℝ)+1)) hab]] at r
  have lc : Real.log (F n (a*x+b*y)) ≤ a*Real.log (F n x)+b*Real.log (F n y) := by
    rw [logF _ hz, logF _ hx, logF _ hy]
    linarith only [l, r, congrArg (fun q : ℝ => q*(Real.log (2^n : ℝ) -
      Real.log (Real.pi * n.factorial))) hab]
  have e := convexOn_exp.2 (Set.mem_univ (Real.log (F n x)))
    (Set.mem_univ (Real.log (F n y))) ha hb hab
  simp only [smul_eq_mul, Real.exp_log (F_pos n (abs_le.mpr hx)),
    Real.exp_log (F_pos n (abs_le.mpr hy))] at e
  simpa only [Real.exp_log (F_pos n (abs_le.mpr hz))] using (Real.exp_le_exp.mpr lc).trans e

private theorem inc {f : ℝ → ℝ} {L R : ℝ} (hf : ConvexOn ℝ (Set.Icc L R) f)
    {x y a b : ℝ} (hxy : x ≤ y) (hab : a ≤ b) (hl : L ≤ x+a) (hr : y+b ≤ R) :
    f (y+a) - f (x+a) ≤ f (y+b) - f (x+b) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hu : x+a ∈ Set.Icc L R := ⟨hl, by linarith⟩
  have hv : y+b ∈ Set.Icc L R := ⟨by linarith, hr⟩
  have p := hf.secant_mono_aux1 hu hv (show x+a < y+a by linarith) (by linarith)
  have q := hf.secant_mono_aux1 hu hv (show x+a < x+b by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < y+b-(x+a) by linarith)
  linarith only [p,q]

private theorem transport_le (n : ℕ) {x y z : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ n)
    (hz : |z| ≤ 1) (hxy : x ≤ y) :
    0 ≤ h (n+1) (y+z) - h (n+1) (x+z) ∧
    h (n+1) (y+z) - h (n+1) (x+z) ≤ 2 * (h n y - h n x) := by
  let d := fun a => F (n+2) (y+a) - F (n+2) (x+a)
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  have ord (a b : ℝ) (ha : -2 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) : d a ≤ d b :=
    inc (F_convex (n+2)) hxy hab (by push_cast; linarith) (by push_cast; linarith)
  have mid : d (z+1) - d (z-1) = 2*(h (n+1) (y+z)-h (n+1) (x+z)) := by
    unfold d
    rw [← add_assoc, ← add_assoc, ← add_sub_assoc, ← add_sub_assoc,
      F_plus (n+1) (added hy hz), F_plus (n+1) (added hx hz),
      F_minus (n+1) (added hy hz), F_minus (n+1) (added hx hz)]
    ring
  have side (u : ℝ) (hu : |u| ≤ n) :
      F (n+2) (u+2) - F (n+2) (u+ -2) = 4*h n u := by
    have eq : F (n+2) (u+1-1) = F (n+2) (u-1+1) := by ring_nf
    rw [F_minus (n+1) (fp hu), F_plus (n+1) (fm hu)] at eq
    rw [show u+2=u+1+1 by ring, show u+ -2=u-1-1 by ring,
      F_plus (n+1) (fp hu), F_minus (n+1) (fm hu)]
    linarith only [eq,F_plus n hu,F_minus n hu]
  have wide : d 2 - d (-2) = 4*(h n y - h n x) := by
    unfold d
    linarith only [side x hx,side y hy]
  constructor <;> linarith only [mid,wide,ord (z-1) (z+1) (by linarith) (by linarith) (by linarith),
    ord (-2) (z-1) le_rfl (by linarith) (by linarith),
    ord (z+1) 2 (by linarith) le_rfl (by linarith)]

theorem transport (n : ℕ) {x y z : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ n) (hz : |z| ≤ 1) :
    |h (n+1) (x+z) - h (n+1) (y+z)| ≤ 2 * |h n x - h n y| := by
  rcases le_total x y with hxy|hyx
  · obtain ⟨p,q⟩ := transport_le n hx hy hz hxy
    rw [abs_sub_comm, abs_of_nonneg p, abs_sub_comm (h n x)]
    exact q.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · obtain ⟨p,q⟩ := transport_le n hy hx hz hyx
    rw [abs_of_nonneg p]
    exact q.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end Gossip
