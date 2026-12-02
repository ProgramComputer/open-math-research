import IntermediateCoefficientWeights
import AdaptiveFrontWeights
import SmallRowFarColor
import WeightedOriginalRatios

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real Set Polynomial OpenMathResearch.LongCycleExcedances

private theorem window_mesh {n j : ℕ} (h : j ≤ ⌊sqrt (n:ℝ)/2⌋₊) : 4*j^2 ≤ n := by
  have hr : (j:ℝ) ≤ sqrt (n:ℝ)/2 := (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0:ℝ)≤j) hr 2
  have hn := sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  exact_mod_cast (show (4:ℝ)*(j:ℝ)^2 ≤ n by nlinarith only [sq,hn])

/-- A suppressed adjacent coefficient ratio gives an actual exterior root of
the original row with its strict successor sign. -/
theorem original_signed_window_of_increment_bounds {n k h : ℕ} (hn : 251 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊)
    (near : ∀ p q : ℕ, 0<p → 0<q → 4*p^2≤n → q≤⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1 →
      let α := windowAlpha (enumerator n k) n
      let δ := windowDelta (enumerator n k) (enumerator (n+1) k) n;
      -(1/1000:ℝ) < δ p/α q ∧ δ p/α q < 67/100 ∧
        (p≤⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊ → q≤⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊ → δ p/α q < 57/100))
    (far : ∀ j : ℕ, ⌊sqrt (n:ℝ)/2⌋₊ < j →
      let l := j-(h+1)
      let α := windowAlpha (enumerator n k) n
      let δ := windowDelta (enumerator n k) (enumerator (n+1) k) n;
      |δ j|/α (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1))
    (suppression : let α := windowAlpha (enumerator n k) n
      max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150) :
    let P := enumerator n k
    let Q := enumerator (n+1) k
    let u := (windowAlpha P n h/windowAlpha P n (h+1))*((h:ℝ)/((h:ℝ)+1))^n
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w)=0 ∧ 0<(-1:ℝ)^(h+1)*Q.eval (-w) := by
  let P := enumerator n k
  let Q := enumerator (n+1) k
  let α := windowAlpha P n
  let δ := windowDelta P Q n
  let H := ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊
  let J := ⌊sqrt (n:ℝ)/2⌋₊
  let ρ := α h/α (h+1)
  let u := ρ*((h:ℝ)/((h:ℝ)+1))^n
  have hhH : h ≤ H := hH
  have hJ : h+2 ≤ J := small_row_exterior_near_neighbor hn hH
  have positive (q : ℕ) (hq : 0<q) (hcen : q ≤ H+1) : 0 < α q := by
    have last := small_row_exterior_near_neighbor (h:=H) hn (le_refl _)
    have lower := original_weighted_lower_envelope (n:=n) (by omega) hk hkn hq
      (window_mesh (by omega))
    have pos : 0 < min (1:ℝ) ((n:ℝ)/(k*q)) := lt_min (by norm_num) (by positivity)
    exact (div_pos pos (by norm_num)).trans_le lower
  have hα := positive h hh (by omega)
  have hβ := positive (h+1) (by omega) (by omega)
  have hρ : 0<ρ := div_pos hα hβ
  obtain ⟨ha,hu,bal⟩ := window_balance P n hh hα hβ
  change 0<u at hu
  change u*P.coeff (h+1)=P.coeff h at bal
  have budget : max ρ (1/ρ)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
    dsimp only [ρ]
    rw [one_div_div]
    exact suppression
  have rel (p q : ℕ) (hp : 0<p) (hq : 0<q) (hm : p ≤ J) (hcen : q ≤ H+1) :
      -(1/1000:ℝ) < δ p/α q ∧ δ p/α q < 67/100 := by
    have e := near p q hp hq (window_mesh hm) hcen
    exact ⟨e.1,e.2.1⟩
  have atCenter : δ h/α h < 57/100 :=
    (near h h hh hh
      (window_mesh (by omega)) (show h ≤ H+1 by omega)).2.2 hH hH
  have absolute (p q : ℕ) (hp : 0<p) (hq : 0<q) (hm : p ≤ J) (hcen : q ≤ H+1) :
      |δ p/α q| ≤ 67/100 := by
    have e := rel p q hp hq hm hcen
    exact abs_le.mpr ⟨by linarith only [e.1],e.2.le⟩
  have nonnegative (p : ℕ) : 0 ≤ α p :=
    div_nonneg (RunColors.original_coeff_envelope n k p hk).1 (by positivity)
  have rat (p q : ℕ) (hp : 0<p) (hq : 0<q) (hcen : q ≤ H+1) :
      α p/α q ≤ (128/25:ℝ)*max 1 ((q:ℝ)/p) := by
    have last := small_row_exterior_near_neighbor (h:=H) hn (le_refl _)
    exact (original_weighted_coefficient_ratio (by omega : 64 ≤ n) hk hkn hp hq
      (window_mesh (by omega))).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one (le_max_left _ _)))
  have centers := intermediate_shift_at_centers P Q n hh bal hα hβ
    atCenter
    (rel (h+1) (h+1) (by omega) (by omega) (by omega) (by omega)).1
  let W := frontCoefficientWeight h (17/20*u) (23/20*u)
  let S := Q-C (h:ℝ)*P
  have left (j : ℕ) (hj : j<h) :
      |P.coeff j| * W j ≤ P.coeff h*windowTail 11 6 1 (h-j) ∧
      |S.coeff j| * W j ≤ P.coeff h*windowTail 13 24 2 (h-j) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · have rowzero (m : ℕ) (hm : 0 < m) : (enumerator m k).coeff 0=0 := by
        obtain ⟨lo,hi⟩ := RunColors.original_coeff_envelope m k 0 hk
        simp only [Nat.cast_zero,zero_pow hm.ne'] at hi
        exact le_antisymm hi lo
      have z : P.coeff 0=0 := rowzero n (by omega)
      have t : S.coeff 0=0 := by
        dsimp only [S]
        rw [coeff_sub,coeff_C_mul,z, (show Q.coeff 0=0 from rowzero (n+1) (by omega))]
        ring
      rw [z,t,abs_zero,zero_mul]
      unfold windowTail
      split_ifs <;> constructor <;> positivity
    · have q := rat j h hj0 hh (by omega)
      have hpos : (0:ℝ)<j := Nat.cast_pos.mpr hj0
      have hj1 : (1:ℝ)≤j := by exact_mod_cast hj0
      have hle : (j:ℝ) ≤ h := by exact_mod_cast hj.le
      have r : (h:ℝ)/j ≤ ((h-j:ℕ):ℝ)+1 := by
        rw [Nat.cast_sub hj.le]
        apply (div_le_iff₀ hpos).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hle)]
      rw [max_eq_right ((one_le_div hpos).mpr hle)] at q
      exact intermediate_left_weights_wider P Q n hh hj0 hj hα (div_nonneg (nonnegative j) hα.le)
        (q.trans (mul_le_mul_of_nonneg_left r (by norm_num)))
        (absolute j h hj0 hh (by omega) (by omega))
        (front_intermediate_bare_left_weight hh hj.le hρ budget)
  have right (j : ℕ) (hj : h+1<j) :
      |P.coeff j| * W j ≤ P.coeff h*windowTail 6 6 1 (j-(h+1)) ∧
      |S.coeff j| * W j ≤ P.coeff h*windowTail 13 24 2 (j-(h+1)) := by
    let l := j-(h+1)
    have hl : 0<l := by dsimp [l]; omega
    have hlR : (1:ℝ)≤l := by exact_mod_cast hl
    have jpos : (0:ℝ)<j := Nat.cast_pos.mpr (by omega)
    apply intermediate_right_weights_wider P Q n hj hu hβ bal (div_nonneg (nonnegative j) hβ.le)
    · have r := rat j (h+1) (by omega) (by omega) (by omega)
      rw [max_eq_left ((div_le_one jpos).mpr (by exact_mod_cast hj.le))] at r
      change α j/α (h+1) ≤ (128/25)*((l:ℝ)+1)
      linarith only [r,hlR]
    · change |δ j/α (h+1)| ≤ 15*(l:ℝ)*((l:ℝ)+1)
      by_cases near : j ≤ J
      · have e := absolute j (h+1) (by omega) (by omega) near (by omega)
        nlinarith only [e,hlR,sq_nonneg (l:ℝ)]
      · rw [abs_div,abs_of_pos hβ]
        exact far j (by omega : J<j)
    · intro one
      have near : j ≤ J := by omega
      have r := rat j (h+1) (by omega) (by omega) (by omega)
      rw [max_eq_left ((div_le_one jpos).mpr (by exact_mod_cast hj.le)),mul_one] at r
      exact ⟨r,absolute j (h+1) (by omega) (by omega) near (by omega)⟩
    · exact front_intermediate_bare_right_weight hh hj.le hρ budget
  exact signed_root_from_low_aspect_tails P Q ha hu rfl bal
    ⟨fun j hj => (left j hj).1,fun j hj => (right j hj).1⟩ centers.1 centers.2
    ⟨fun j hj => (left j hj).2,fun j hj => (right j hj).2⟩

#print axioms original_signed_window_of_increment_bounds
end RepositoryQuotientAudit
