import IntermediateCoefficientWeights
import IntermediateRankSuppression
import IntermediateRelativeStep
import LowAspectRelativeStep
import IntermediateFarColor
import AdaptiveFrontWeights

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real Set Polynomial OpenMathResearch.LongCycleExcedances

private theorem window_mesh {n j : ℕ} (h : j ≤ ⌊sqrt (n:ℝ)/2⌋₊) : 4*j^2 ≤ n := by
  have hr : (j:ℝ) ≤ sqrt (n:ℝ)/2 := (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0:ℝ)≤j) hr 2
  have hn := sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  exact_mod_cast (show (4:ℝ)*(j:ℝ)^2 ≤ n by nlinarith only [sq,hn])

private theorem window_one_extra {n h : ℕ} (hn : 1000 ≤ n) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    h+2 ≤ ⌊sqrt (n:ℝ)/2⌋₊ := by
  have hv : 30 ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hr : (h:ℝ) ≤ 7/20*sqrt (n:ℝ) := (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  apply Nat.le_floor
  push_cast
  linarith only [hr,hv]

/-- Each intermediate exterior balance contains an actual old negative root.
The sign of the literal successor there is strict in the required direction. -/
theorem original_signed_window_from_two {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (sector : (4*k ≤ n ∧ n ≤ 20*k) ∨ (2*k ≤ n ∧ n ≤ 4*k))
    (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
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
  have hc : 2*k ≤ n := by omega
  have hk : 2 ≤ k := by omega
  have h21 : n ≤ 21*k := by omega
  have hhH : h ≤ H := hH
  have hJ : h+2 ≤ J := window_one_extra hn hH
  have positive (q : ℕ) (hq : 0<q) (hcen : q ≤ H+1) : 0 < α q :=
    (show 0 < 99/(100*(1+(8/3:ℝ)*((k:ℝ)*q/n))) by positivity).trans_le
      (original_intermediate_front_alpha_lower_at_rank_from_two hn hN.le hq hc h21 hcen)
  have hα := positive h hh (by omega)
  have hβ := positive (h+1) (by omega) (by omega)
  have hρ : 0<ρ := div_pos hα hβ
  obtain ⟨ha,hu,bal⟩ := window_balance P n hh hα hβ
  change 0<u at hu
  change u*P.coeff (h+1)=P.coeff h at bal
  have budget : max ρ (1/ρ)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
    dsimp only [ρ]
    rw [one_div_div]
    exact original_intermediate_rank_suppression_from_two hn hN.le hc h21 hh hH
  have rel (p q : ℕ) (hp : 0<p) (hq : 0<q) (hm : p ≤ J) (hcen : q ≤ H+1) :
      -(1/1000:ℝ) < δ p/α q ∧ δ p/α q < 72/100 := by
    rcases sector with old|low
    · have e := intermediate_relative_step hn hN old.1 old.2 hp hq (window_mesh hm) hcen
      exact ⟨e.1,e.2.trans (by norm_num)⟩
    · have e := low_aspect_relative_step_of_size false hn (by omega) hN.le low.1 low.2 hp hq (window_mesh hm) hcen
      exact ⟨e.1,e.2.1⟩
  have atCenter : δ h/α h < 59/100 := by
    rcases sector with old|low
    · have e := intermediate_relative_step (p:=h) (q:=h) hn hN old.1 old.2 hh hh
        (window_mesh (show h ≤ J by omega)) (by omega : h ≤ H+1)
      exact e.2.trans (by norm_num)
    · have e := low_aspect_relative_step_of_size false (p:=h) (q:=h) hn (by omega) hN.le low.1 low.2 hh hh
        (window_mesh (show h ≤ J by omega)) (by omega : h ≤ H+1)
      exact e.2.2 hH hH
  have absolute (p q : ℕ) (hp : 0<p) (hq : 0<q) (hm : p ≤ J) (hcen : q ≤ H+1) :
      |δ p/α q| ≤ 72/100 := by
    have e := rel p q hp hq hm hcen
    exact abs_le.mpr ⟨by linarith only [e.1],e.2.le⟩
  have nonnegative (p : ℕ) : 0 ≤ α p :=
    div_nonneg (RunColors.original_coeff_envelope n k p hk).1 (by positivity)
  have rat (p q : ℕ) (hp : 0<p) (hq : 0<q) (hm : p ≤ J) (hcen : q ≤ H+1) :
      α p/α q ≤ (128/25:ℝ)*max 1 ((q:ℝ)/p) :=
    original_intermediate_window_ratio_from_two hn hN.le hc h21 hp hq (window_mesh hm) hcen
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
    · have q := rat j h hj0 hh (by omega) (by omega)
      have hpos : (0:ℝ)<j := Nat.cast_pos.mpr hj0
      have hj1 : (1:ℝ)≤j := by exact_mod_cast hj0
      have hle : (j:ℝ) ≤ h := by exact_mod_cast hj.le
      have r : (h:ℝ)/j ≤ ((h-j:ℕ):ℝ)+1 := by
        rw [Nat.cast_sub hj.le]
        apply (div_le_iff₀ hpos).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hle)]
      rw [max_eq_right ((one_le_div hpos).mpr hle)] at q
      exact intermediate_left_weights_from_1000 P Q n hh hj0 hj hα (div_nonneg (nonnegative j) hα.le)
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
    apply intermediate_right_weights_from_1000 P Q n hj hu hβ bal (div_nonneg (nonnegative j) hβ.le)
    · by_cases near : j ≤ J
      · have r := rat j (h+1) (by omega) (by omega) near (by omega)
        rw [max_eq_left ((div_le_one jpos).mpr (by exact_mod_cast hj.le))] at r
        change α j/α (h+1) ≤ (128/25)*((l:ℝ)+1)
        linarith only [r,hlR]
      · rcases sector with old|low
        · have f := (original_intermediate_far_color_ratios hn hN.le old.1 h21 hH (by omega : J<j)).2.2.2.2.1
          change α j/α (h+1) ≤ 3*((l:ℝ)+1) at f
          change α j/α (h+1) ≤ (128/25)*((l:ℝ)+1)
          linarith only [f,hlR]
        · exact (original_low_aspect_intermediate_far_ratios_from_1000 hn hN.le low.1 low.2 hH
            (by omega : J<j)).2.2.2.2.1
    · change |δ j/α (h+1)| ≤ 15*(l:ℝ)*((l:ℝ)+1)
      by_cases near : j ≤ J
      · have e := absolute j (h+1) (by omega) (by omega) near (by omega)
        nlinarith only [e,hlR,sq_nonneg (l:ℝ)]
      · rw [abs_div,abs_of_pos hβ]
        rcases sector with old|low
        · exact (original_intermediate_far_color_ratios hn hN.le old.1 h21 hH (by omega : J<j)).2.2.2.2.2
        · exact (original_low_aspect_intermediate_far_ratios_from_1000 hn hN.le low.1 low.2 hH
            (by omega : J<j)).2.2.2.2.2
    · intro one
      have near : j ≤ J := by omega
      have r := rat j (h+1) (by omega) (by omega) near (by omega)
      rw [max_eq_left ((div_le_one jpos).mpr (by exact_mod_cast hj.le)),mul_one] at r
      exact ⟨r,absolute j (h+1) (by omega) (by omega) near (by omega)⟩
    · exact front_intermediate_bare_right_weight hh hj.le hρ budget
  exact signed_root_from_low_aspect_tails_from_1000 P Q ha hu rfl bal
    ⟨fun j hj => (left j hj).1,fun j hj => (right j hj).1⟩ centers.1 centers.2
    ⟨fun j hj => (left j hj).2,fun j hj => (right j hj).2⟩

theorem original_signed_window_on_both_ranges {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (sector : (4*k ≤ n ∧ n ≤ 20*k) ∨ ((3300 ≤ n ∧ 1500 ≤ k) ∧ 2*k ≤ n ∧ n ≤ 4*k))
    (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let P := enumerator n k
    let Q := enumerator (n+1) k
    let u := (windowAlpha P n h/windowAlpha P n (h+1))*((h:ℝ)/((h:ℝ)+1))^n
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w)=0 ∧ 0<(-1:ℝ)^(h+1)*Q.eval (-w) :=
  original_signed_window_from_two hn hN (sector.imp id And.right) hh hH

theorem original_intermediate_signed_window {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let P := enumerator n k
    let Q := enumerator (n+1) k
    let u := (windowAlpha P n h/windowAlpha P n (h+1))*((h:ℝ)/((h:ℝ)+1))^n
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w)=0 ∧ 0<(-1:ℝ)^(h+1)*Q.eval (-w) :=
  original_signed_window_on_both_ranges hn hN (Or.inl ⟨hc,hK⟩) hh hH

#print axioms original_signed_window_from_two
#print axioms original_signed_window_on_both_ranges
#print axioms original_intermediate_signed_window
end RepositoryQuotientAudit
