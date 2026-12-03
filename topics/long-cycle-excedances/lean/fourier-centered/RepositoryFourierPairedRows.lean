import FourierPairedRows
import FourierSelectedRadius
import FourierOriginalErrorPair
import RepositoryFourierMinorSums
import RepositoryContourCoefficient

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances Finset Real LongCycles

open private pi_le_row_pole_norm from RepositoryContourCoefficient

/-- The separated circle and both normalized errors for one original row pair. -/
def WideBoundaryBounds (n k : ℕ) (s : ℝ) : Prop :=
    let x := (n:ℝ)/k
    let p := (s:ℂ)+(π:ℂ)*Complex.I
    let r := ‖p‖
    let c := min (1/25:ℝ) (4/x)
    let T := seriesValue (coherentTilt k (-Real.exp (-s)))
    let S := π/r
    1≤(n:ℝ)*S^2 →
    ∃ a ∈ ({2-2*c,2}:Set ℝ), ∃ R : ℝ, 0<R ∧ R^2=r^2*(1+a/(k:ℝ)) ∧
      (∀ l : ℤ, c*r^2/(k:ℝ) ≤ |R^2-‖fourierRowPole s l‖^2|) ∧
      let F := normalizedFourierIntegral (originalFourierTrace k s R)
      let W := r/(2*‖T p‖)*(r/R)^n
      W*‖F n‖ < 1/25 ∧ W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(s/r:ℝ)*F n‖ < S/25

/-- Both actual minor-pole sums on every admissible contour. -/
def WideMinorBounds (n k : ℕ) (s : ℝ) : Prop :=
  ∀ {R : ℝ}, 0≤R → ∀ I : Finset ℕ,
    let p := coherentPole s 0
    let r := ‖p‖
    let w := fun i : ℕ => coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-Real.exp (-s)))
    let u := fun i => (T (w i)/(‖T p‖:ℂ))*((r:ℂ)/w i)^(n+1)
    R^2 ≤ r^2*(1+2/(k:ℝ)) → 1 ≤ (n:ℝ)*(π/r)^2 → (∀ i ∈ I, ‖w i‖ ≤ R) →
    ‖∑ i ∈ I, u i‖ ≤ 1/12 ∧ ‖∑ i ∈ I, ((r:ℂ)/w i-(s/r:ℝ))*u i‖ ≤ (π/r)/4


/-- The two original normalized boundary terms on a specified circle. -/
def OriginalFourierBoundaryPair (n k : ℕ) (s R : ℝ) : Prop :=
  let p := fourierRowPole s 0
  let r := ‖p‖
  let T := contourNumerator k s
  let F := normalizedFourierIntegral (originalFourierTrace k s R)
  let W := r/(2*‖T p‖)*(r/R)^n
  W*‖F n‖ < 1/25 ∧
    W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(s/r:ℝ)*F n‖ < (π/r)/25

/-- The two boundary terms with explicit bounds for the old coefficient
and the adjacent contrast in units of the principal sine. -/
def OriginalFourierBoundaryCaps (n k : ℕ) (s R B₀ B₁ : ℝ) : Prop :=
  let p := fourierRowPole s 0
  let r := ‖p‖
  let T := contourNumerator k s
  let F := normalizedFourierIntegral (originalFourierTrace k s R)
  let W := r/(2*‖T p‖)*(r/R)^n
  W*‖F n‖ < B₀ ∧
    W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(s/r:ℝ)*F n‖ < B₁*(π/r)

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

/-- On one regular circle the original row errors use separate contour and
minor-residue budgets. -/
theorem centered_errors_at_original_fourier_contour {n k : ℕ} {B₀ B₁ M₀ M₁ : ℝ} (hk : 2 ≤ k) {s R : ℝ} (hs : 0 ≤ s)
    (hR : 0 < R) (hpr : ‖fourierRowPole s 0‖ < R)
    (hregular : ∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R)
    (hboundary : OriginalFourierBoundaryCaps n k s R B₀ B₁)
    (hminor : OriginalMinorPoleCaps n k s R M₀ M₁) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let S := π/r
    let C := s/r
    let T := contourNumerator k s
    let U := ‖T p‖
    let a := T p/(U:ℂ)*((r:ℂ)/p)^(n+1)
    let Y := fun q : ℕ => r^(q+1)/(2*U) *
      ((enumerator q k).eval (-Real.exp (-s))/((1+Real.exp (-s))^(q+1)*q.factorial))
    ‖a‖ = 1 ∧ |Y n-a.re| < M₀+B₀ ∧
      |Y (n+1)-C*Y n-S*a.im| < (M₁+B₁)*S := by
  intro p r S C T U a Y
  have him : p.im=π := by simp [p,fourierRowPole]
  have hr : 0<r := Real.pi_pos.trans_le (him ▸ (le_abs_self p.im).trans (Complex.abs_im_le_norm p))
  have hU : 0<U := by
    dsimp only [U,T,contourNumerator]
    rw [seriesValue_original_coherentTilt (by omega : 2 ≤ k),Complex.norm_exp]
    exact Real.exp_pos _
  have hN (z : ℂ) : T ((starRingEnd ℂ) z)=(starRingEnd ℂ) (T z) := by
    dsimp only [T,contourNumerator]
    rw [seriesValue_original_coherentTilt (by omega : 2 ≤ k),seriesValue_original_coherentTilt (by omega : 2 ≤ k),←Complex.exp_conj]
    simp only [map_sum,map_mul,map_pow,Complex.conj_ofReal]
  obtain ⟨hF,hG⟩ := hboundary
  obtain ⟨P,hP⟩ := finite_poles_in_circle s R
  let I := Finset.range (enclosedPositiveCount s R-1)
  have henc (i : ℕ) (hi : i ∈ I) : ‖fourierRowPole s ((i+1:ℕ):ℤ)‖ ≤ R := by
    apply le_of_lt
    apply (positive_enclosed_pole_index hpr (i+1)).mp
    change i ∈ Finset.range (enclosedPositiveCount s R-1) at hi
    have := Finset.mem_range.mp hi
    omega
  obtain ⟨hv,hv'⟩ := hminor I henc
  let old := (contourCoeff n k s).re
  let next := (contourCoeff (n+1) k s).re
  let F := normalizedFourierIntegral (originalFourierTrace k s R)
  let G := ((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(C:ℂ)*F n
  have ho := original_contour_coefficient (by omega : 2≤k) hs hR P hregular hP n
  have ha := original_contour_adjacent (by omega : 2≤k) hs hR P hregular hP n (r:ℂ) (C:ℂ)
  change (r:ℂ)*contourCoeff (n+1) k s-(C:ℂ)*contourCoeff n k s =
    (((r:ℂ)/(R:ℂ))*F ((n+1:ℕ):ℤ)-(C:ℂ)*F n)/(R:ℂ)^n +
      ∑ w ∈ P, ((r:ℂ)/w-(C:ℂ))*(T w/w^(n+1)) at ha
  rw [Nat.cast_succ] at ha
  have hadj : ((r*next-C*old:ℝ):ℂ) = G/(R:ℂ)^n +
      ∑ w ∈ P, ((r:ℂ)/w-(C:ℂ))*(T w/w^(n+1)) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    exact ha
  obtain ⟨hunit,hY,hZ⟩ := paired_row_errors_from_contour n s R P T hN old next (F n) G hpr hP hU ho hadj
  refine ⟨hunit,hY.trans_lt ?_,hZ.trans_lt ?_⟩
  · linarith only [hF,hv]
  · rw [add_mul]
    linarith only [hG,hv']

/-- The original centered pair from the two boundary estimates and the
actual minor sums on any regular circle enclosing the principal pole. -/
theorem centered_rows_at_original_fourier_contour {n k : ℕ} (hk : 2 ≤ k) {s R : ℝ} (hs : 0 ≤ s)
    (hR : 0 < R) (hpr : ‖fourierRowPole s 0‖ < R)
    (hregular : ∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R)
    (hboundary : OriginalFourierBoundaryPair n k s R)
    (hminor : ∀ I : Finset ℕ,
      let p := fourierRowPole s 0
      let r := ‖p‖
      let w := fun i : ℕ => fourierRowPole s ((i+1:ℕ):ℤ)
      let T := contourNumerator k s
      let u := fun i => (T (w i)/(‖T p‖:ℂ))*((r:ℂ)/w i)^(n+1)
      (∀ i ∈ I, ‖w i‖ ≤ R) →
        ‖∑ i ∈ I, u i‖ ≤ 1/12 ∧
          ‖∑ i ∈ I, ((r:ℂ)/w i-(s/r:ℝ))*u i‖ ≤ (π/r)/4) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let S := π/r
    let C := s/r
    let T := contourNumerator k s
    let U := ‖T p‖
    let a := T p/(U:ℂ)*((r:ℂ)/p)^(n+1)
    let Y := fun q : ℕ => r^(q+1)/(2*U) *
      ((enumerator q k).eval (-Real.exp (-s))/((1+Real.exp (-s))^(q+1)*q.factorial))
    |Y n-a.re| < 37/300 ∧ |Y (n+1)-C*Y n-S*a.im| < (29/100)*S ∧
      ((enumerator n k).eval (-Real.exp (-s))=0 →
        99/100 < |a.im| ∧ 0<(enumerator (n+1) k).eval (-Real.exp (-s))*a.im) := by
  intro p r S C T U a Y
  have hb : OriginalFourierBoundaryCaps n k s R (1/25) (1/25) := by
    refine ⟨hboundary.1,hboundary.2.trans_eq ?_⟩
    ring
  have hm : ∀ I : Finset ℕ,
      let w := fun i : ℕ => fourierRowPole s ((i+1:ℕ):ℤ)
      let u := fun i => (T (w i)/(‖T p‖:ℂ))*((r:ℂ)/w i)^(n+1)
      (∀ i ∈ I, ‖w i‖ ≤ R) →
        ‖∑ i ∈ I, u i‖ ≤ 1/12 ∧
          ‖∑ i ∈ I, ((r:ℂ)/w i-(s/r:ℝ))*u i‖ ≤ (1/4)*(π/r) := by
    intro I w u h
    obtain ⟨h₀,h₁⟩ := hminor I h
    exact ⟨h₀,h₁.trans_eq (by ring)⟩
  obtain ⟨hunit,hE,hD⟩ :=
    centered_errors_at_original_fourier_contour hk hs hR hpr hregular hb hm
  have h₀ : |Y n-a.re| < 37/300 := hE.trans_eq (by norm_num)
  have h₁ : |Y (n+1)-C*Y n-S*a.im| < 29/100*S := hD.trans_eq (by ring)
  refine ⟨h₀,h₁,?_⟩
  intro root
  have hY : Y n = 0 := by dsimp only [Y]; rw [root]; simp
  rw [hY,zero_sub,abs_neg] at h₀
  have hr : 0 < r := pi_pos.trans_le (pi_le_row_pole_norm s 0)
  have hS : 0 < S := div_pos pi_pos hr
  obtain ⟨hIm,hNext⟩ := paired_fourier_sign_at_zero hS hunit h₀
    (by simpa only [hY,mul_zero,sub_zero] using h₁)
  have hU : 0 < U := by
    dsimp only [U,T,contourNumerator]
    rw [seriesValue_original_coherentTilt hk,Complex.norm_exp]
    exact exp_pos _
  let v := (enumerator (n+1) k).eval (-exp (-s))
  let q := r^(n+2)/(2*U)/((1+exp (-s))^(n+2)*(n+1).factorial)
  have hq : 0 < q := by dsimp only [q]; positivity
  have heq : Y (n+1)*a.im = q*(v*a.im) := by dsimp only [Y,q,v]; ring
  rw [heq] at hNext
  exact ⟨hIm,pos_of_mul_pos_right hNext hq.le⟩


theorem centered_rows_from_original_fourier_bounds {n k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (hx : 48 ≤ (n:ℝ)/k) (hb : WideBoundaryBounds n k s) (hminor : WideMinorBounds n k s) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let S := π/r
    let C := s/r
    let T := contourNumerator k s
    let U := ‖T p‖
    let a := T p/(U:ℂ)*((r:ℂ)/p)^(n+1)
    let Y := fun q : ℕ => r^(q+1)/(2*U) *
      ((enumerator q k).eval (-Real.exp (-s))/((1+Real.exp (-s))^(q+1)*q.factorial))
    1 ≤ (n:ℝ)*S^2 →
    |Y n-a.re| < 37/300 ∧ |Y (n+1)-C*Y n-S*a.im| < (29/100)*S ∧
      ((enumerator n k).eval (-Real.exp (-s))=0 →
        99/100 < |a.im| ∧ 0<(enumerator (n+1) k).eval (-Real.exp (-s))*a.im) := by
  intro p r S C T U a Y hmid
  have hp : p=(s:ℂ)+(π:ℂ)*Complex.I := by simp [p,fourierRowPole]
  have hr : 0 < r := pi_pos.trans_le (pi_le_row_pole_norm s 0)
  dsimp only [WideBoundaryBounds] at hb
  rw [←hp] at hb
  obtain ⟨shift,hshift,R,hR,hR2,hgap,hF,hG⟩ := hb hmid
  obtain ⟨hpr,hcap,hregular⟩ :=
    selected_radius_geometry (by omega) hx hr hR (fourierRowPole s) hshift hR2 hgap
  exact centered_rows_at_original_fourier_contour hk hs hR hpr hregular ⟨hF,hG⟩
    (fun I henc => hminor hR.le I hcap hmid henc)

theorem original_wide_centered_rows {n k : ℕ} (hk : 100 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (hx : 48 ≤ (n:ℝ)/k) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let S := π/r
    let C := s/r
    let T := contourNumerator k s
    let U := ‖T p‖
    let a := T p/(U:ℂ)*((r:ℂ)/p)^(n+1)
    let Y := fun q : ℕ => r^(q+1)/(2*U) *
      ((enumerator q k).eval (-Real.exp (-s))/((1+Real.exp (-s))^(q+1)*q.factorial))
    1 ≤ (n:ℝ)*S^2 →
    |Y n-a.re| < 37/300 ∧ |Y (n+1)-C*Y n-S*a.im| < (29/100)*S ∧
      ((enumerator n k).eval (-Real.exp (-s))=0 →
        99/100 < |a.im| ∧ 0<(enumerator (n+1) k).eval (-Real.exp (-s))*a.im) := by
  apply centered_rows_from_original_fourier_bounds (by omega) hs hx
  · have hk0 : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    have hn : (n:ℝ)=((n:ℝ)/k)*(k:ℝ) := (div_mul_cancel₀ _ hk0.ne').symm
    have h := original_normalized_fourier_errors hk hx hn hs
    dsimp only [WideBoundaryBounds]
    intro hm
    apply h
    rw [←mul_assoc,←hn]
    exact hm
  · exact fun hR I => original_fourier_minor_sums hk hs hR I

#print axioms centered_errors_at_original_fourier_contour
#print axioms centered_rows_at_original_fourier_contour
#print axioms centered_rows_from_original_fourier_bounds
#print axioms original_wide_centered_rows
end RepositoryQuotientAudit
