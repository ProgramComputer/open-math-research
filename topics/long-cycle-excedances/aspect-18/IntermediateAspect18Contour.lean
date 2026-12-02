import RepositoryMediumWideRootTransfer
import OriginalIntermediateTwoCircleTrace
import IntermediateOriginalWindow
import HighAspectPhaseCap
import OrderedWindowSample

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real Finset

private theorem medium_uniform_join_height_of_aspect18 {n k : ℕ} (hn : 1000 ≤ n)
    (ha : 18*k ≤ n) : 10*sqrt (k:ℝ) < uniformJoinLog n := by
  have hp : (18:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast ha
  have h := sqrt_le_sqrt hp
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 18)] at h
  have hs : (25/6:ℝ) ≤ sqrt 18 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp' := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (k:ℝ))
  exact (show 10*sqrt (k:ℝ) ≤ (12/5)*sqrt (n:ℝ) by linarith only [h,hp']).trans_lt
    (medium_uniform_join_geometry_strong hn).2.2.2.1

/-- The bounded-aspect exterior witnesses already precede the fractional
sample used by the common contour. -/
theorem original_intermediate_exterior_before_fractional_sample {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 2 ≤ k) (hl : 4*k ≤ n) (hu : n ≤ 20*k) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧ (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  apply original_ordered_roots_before_sample (by omega) hk (by omega)
    (original_window_before_fractional_phase hn hk (by omega))
  intro i
  exact original_signed_window_from_two hn hN (Or.inl ⟨hl,hu⟩) (Nat.succ_pos i.val) i.isLt

/-- The minor-pole bounds use the same normalization for both rows. -/
def OriginalMinorPoleCaps (n k : ℕ) (s R M₀ M₁ : ℝ) : Prop :=
  ∀ I : Finset ℕ,
    let p := fourierRowPole s 0
    let r := ‖p‖
    let w := fun i : ℕ => fourierRowPole s ((i+1:ℕ):ℤ)
    let T := contourNumerator k s
    let u := fun i => (T (w i)/(‖T p‖:ℂ))*((r:ℂ)/w i)^(n+1)
    (∀ i ∈ I, ‖w i‖ ≤ R) →
      ‖∑ i ∈ I, u i‖ ≤ M₀ ∧
      ‖∑ i ∈ I, ((r:ℂ)/w i-(s/r:ℝ))*u i‖ ≤ M₁*(π/r)

/-- The literal contour gives the old cosine estimate and strict successor
sign once the joint error budgets fit the principal unit pair. -/
theorem original_signs_at_fourier_contour {n k : ℕ} {s R B₀ B₁ M₀ M₁ : ℝ}
    (hk : 2 ≤ k) (hs : 0 ≤ s) (hR : 0 < R) (hpr : ‖fourierRowPole s 0‖ < R)
    (hregular : ∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R)
    (hboundary : OriginalFourierBoundaryCaps n k s R B₀ B₁)
    (hminor : OriginalMinorPoleCaps n k s R M₀ M₁)
    (hold : 0 ≤ M₀+B₀) (hnew : 0 ≤ M₁+B₁)
    (hhalf : M₀+B₀ ≤ 1/2) (hjoint : (M₀+B₀)^2+(M₁+B₁)^2 < 1) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let T := contourNumerator k s
    let U := ‖T p‖
    let a := T p/(U:ℂ)*((r:ℂ)/p)^(n+1)
    let Y := fun q : ℕ => r^(q+1)/(2*U) *
      ((enumerator q k).eval (-exp (-s))/((1+exp (-s))^(q+1)*q.factorial))
    |Y n-a.re| ≤ 1/2 ∧
      ((enumerator n k).eval (-exp (-s))=0 →
        0<(enumerator (n+1) k).eval (-exp (-s))*a.im) := by
  intro p r T U a Y
  obtain ⟨hunit,hE,hD⟩ :=
    centered_errors_at_original_fourier_contour hk hs hR hpr hregular hboundary hminor
  refine ⟨hE.le.trans hhalf,?_⟩
  intro root
  have hY : Y n=0 := by dsimp only [Y]; rw [root]; simp
  have hρ : 0 < r := by dsimp only [r,p]; rw [original_principal_radius]; exact numeratorRadius_pos s
  have hU : 0 < U := by
    dsimp only [U,T,contourNumerator]
    rw [seriesValue_original_coherentTilt hk,Complex.norm_exp]
    exact exp_pos _
  change |Y n-a.re| < M₀+B₀ at hE
  rw [hY,zero_sub,abs_neg] at hE
  have hS := div_pos pi_pos hρ
  have hsign := (fourier_sign_of_error_budgets hS hold hnew hjoint hunit hE.le
    (by simpa only [hY,mul_zero,sub_zero] using hD.le)).2
  let v := (enumerator (n+1) k).eval (-exp (-s))
  let q := r^(n+2)/(2*U)/((1+exp (-s))^(n+2)*(n+1).factorial)
  have hq : 0 < q := by dsimp only [q]; positivity
  have heq : Y (n+1)*a.im = q*(v*a.im) := by dsimp only [Y,q,v]; ring
  rw [heq] at hsign
  exact pos_of_mul_pos_right hsign hq.le

/-- The weaker Fourier boundary bounds still suffice together with the
larger minor-pole budgets on a single common circle. -/
def IntermediateAspect18Boundary (n k : ℕ) (s : ℝ) : Prop :=
  let r := ‖fourierRowPole s 0‖
  1 ≤ (n:ℝ)*(π/r)^2 →
    ∃ R : ℝ, r < R ∧ R ≤ (1+3/(k:ℝ))*r ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧ OriginalFourierBoundaryCaps n k s R (1/8) (1/4)

/-- The original interlacing proof on the relaxed contour, conditional
only on its boundary and minor-pole estimates. -/
theorem original_intermediate_aspect18_of_contour {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hl : 18*k ≤ n) (hu : n ≤ 20*k)
    (boundary : ∀ s : ℝ, 0 ≤ s → IntermediateAspect18Boundary n k s)
    (minor : ∀ s : ℝ, 0 ≤ s → ∀ R : ℝ, R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ →
      1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2 → OriginalMinorPoleCaps n k s R (1/6) (5/9)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_wide_interlacing_of_signs_and_exterior hn hk (by omega)
    _ (medium_wide_start_phase hn (by omega) (medium_uniform_join_height_of_aspect18 hn hl).le)
    (original_intermediate_exterior_before_fractional_sample hn hN (by omega) (by omega) hu)
  intro s hs
  dsimp only
  intro hphase
  obtain ⟨R,hlt,hcap,hreg,hB⟩ := boundary s hs hphase
  have hρ : 0 < ‖fourierRowPole s 0‖ := by rw [original_principal_radius]; exact numeratorRadius_pos s
  exact original_signs_at_fourier_contour (by omega) hs (hρ.trans hlt) hlt hreg hB
    (minor s hs R hcap hphase) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms original_intermediate_exterior_before_fractional_sample
#print axioms original_signs_at_fourier_contour
#print axioms original_intermediate_aspect18_of_contour
end RepositoryQuotientAudit
