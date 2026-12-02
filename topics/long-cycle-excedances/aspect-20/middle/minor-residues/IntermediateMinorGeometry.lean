import IntermediateMinorArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.IntermediateMinorPoles
open Real

private theorem pi_lower : (157/50:ℝ) ≤ π := by linarith only [pi_gt_d4]
private theorem pi_upper : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]

private theorem ratio_sq_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (hac : a ≤ c) (hdb : d ≤ b) : (a/b)^2 ≤ (c/d)^2 := by
  have h := (div_le_div_of_nonneg_right hac hb.le).trans
    (div_le_div_of_nonneg_left (ha.trans hac) hd hdb)
  exact pow_le_pow_left₀ (div_nonneg ha hb.le) h 2

private theorem shift_antitone {k K : ℕ} (hk : 0 < k) (hK : k ≤ K) :
    6/(K:ℝ)+9/(K:ℝ)^2 ≤ 6/(k:ℝ)+9/(k:ℝ)^2 := by
  have h : (k:ℝ) ≤ K := Nat.cast_le.mpr hK
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hp h)
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le h 2))

private theorem shift_sq {k : ℕ} (hk : 0 < k) :
    (1+3/(k:ℝ))^2 = 1+(6/(k:ℝ)+9/(k:ℝ)^2) := by
  have hp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  field_simp; ring

private theorem support_bound {k p : ℕ} {s r W : ℝ} (hk : 0 < k) (hW : 0 < W)
    (hr : r^2=s^2+π^2) (hw : W^2=s^2+((p:ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) :
    (p:ℝ)^2-1 ≤ (6/(k:ℝ)+9/(k:ℝ)^2)*(1+(s/π)^2) := by
  have h := pow_le_pow_left₀ hW.le hcap 2
  rw [mul_pow,shift_sq hk,hr,hw] at h
  have hh : ((p:ℝ)^2-1)*π^2 ≤ (6/(k:ℝ)+9/(k:ℝ)^2)*(s^2+π^2) := by
    nlinarith only [h]
  calc
    _ ≤ (6/(k:ℝ)+9/(k:ℝ)^2)*(s^2+π^2)/π^2 := (le_div_iff₀ (sq_pos_of_pos pi_pos)).mpr hh
    _ = _ := by rw [div_pow]; field_simp [pi_ne_zero]; ring

private theorem height_size {n : ℕ} {s r : ℝ} (hr : 0 < r) (hR : r^2 = s^2+π^2)
    (hm : 1 ≤ (n:ℝ)*(π/r)^2) : s^2+π^2 ≤ (n:ℝ)*π^2 := by
  rwa [div_pow,←mul_div_assoc,one_le_div (sq_pos_of_pos hr),hR] at hm

/-- Enclosure at the wider radius restricts both the height and odd pole label. -/
theorem minor_box_domain {n k i : ℕ} {s r W : ℝ} (hn : n < 10000) (hk : 8 ≤ k)
    (hs : 0 ≤ s) (hr : 0 < r) (hW : 0 < W)
    (hrsq : r^2 = s^2+π^2) (hWsq : W^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) (hmid : 1 ≤ (n:ℝ)*(π/r)^2) :
    5 ≤ s ∧ s ≤ 315 ∧ i < 46 := by
  let p := 3+2*i
  have hpk : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by dsimp [p]; omega)
  have hle := support_bound (p:=p) (show 0<k by omega) hW hrsq hWsq hcap
  have hshift : 6/(k:ℝ)+9/(k:ℝ)^2 ≤ 57/64 := by
    have h := shift_antitone (show 0 < 8 by decide) hk
    norm_num at h
    exact h
  have hsLo : 5 ≤ s := by
    by_contra! hs5
    have hu := ratio_sq_mono hs pi_pos (by norm_num : (0:ℝ)<157/50) hs5.le pi_lower
    have hb := mul_le_mul hshift (add_le_add (le_refl (1:ℝ)) hu) (by positivity)
      (by norm_num : (0:ℝ)≤57/64)
    have hp8 : (8:ℝ) ≤ (p:ℝ)^2-1 := by
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hpk 2]
    have hh := hp8.trans (hle.trans hb)
    norm_num at hh
  have hsHi : s ≤ 315 := by
    have h := height_size hr hrsq hmid
    have hn' : (n:ℝ)≤9999 := by exact_mod_cast (show n≤9999 by omega)
    have hb : s^2 ≤ 9998*π^2 := by nlinarith only [h,mul_le_mul_of_nonneg_right hn' (sq_nonneg π)]
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le pi_upper 2) (by norm_num : (0:ℝ)≤9998)
    apply le_of_sq_le_sq (hb.trans (hc.trans (by norm_num))) (by norm_num)
  have hu := ratio_sq_mono hs pi_pos (by norm_num : (0:ℝ)<157/50) hsHi pi_lower
  have hq := hle.trans (mul_le_mul hshift (add_le_add (le_refl (1:ℝ)) hu) (by positivity)
    (by norm_num : (0:ℝ)≤57/64))
  have hp : (p:ℝ)<95 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤95) h 2
    nlinarith only [hq,hh]
  have hp' : p < 95 := by exact_mod_cast hp
  exact ⟨hsLo,hsHi,by dsimp [p] at hp'; omega⟩

theorem box_support {b : Box} {k p : ℕ} {s r W : ℝ} (hb : b.Admissible) (hbox : b.Contains k s)
    (hW : 0 < W) (hr : r^2=s^2+π^2) (hw : W^2=s^2+((p:ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) : (p:ℝ)^2-1 ≤ (b.support:ℝ) := by
  obtain ⟨hk,_,_,hlo,_,_⟩ := hb
  obtain ⟨hK,_,hslo,hshi⟩ := hbox
  have hs : 0 ≤ s := (Nat.cast_nonneg b.lo).trans hslo
  have hu := ratio_sq_mono hs pi_pos (by norm_num : (0:ℝ)<157/50) hshi pi_lower
  have hh := support_bound (show 0 < k by omega) hW hr hw hcap
  unfold Box.support Box.shift Box.lowerPi
  push_cast
  exact hh.trans (mul_le_mul (shift_antitone (by omega) hK) (add_le_add (le_refl (1:ℝ)) hu)
    (by positivity) (by positivity))

theorem box_size_at {b : Box} {n k sizeFloor aspect : ℕ} {s r : ℝ} (hn : sizeFloor ≤ n) (ha : aspect*k ≤ n)
    (hbox : b.Contains k s) (hr : 0 < r) (hrsq : r^2=s^2+π^2)
    (hm : 1 ≤ (n:ℝ)*(π/r)^2) : (b.sizeLowerAt sizeFloor aspect:ℝ) ≤ n := by
  obtain ⟨hkl,_,hsl,_⟩ := hbox
  have hs := height_size hr hrsq hm
  have hh : 1+(s/π)^2 ≤ n := by
    rw [div_pow]
    have he : 1+s^2/π^2 = (s^2+π^2)/π^2 := by field_simp [pi_ne_zero]; ring
    rw [he]
    exact (div_le_iff₀ (sq_pos_of_pos pi_pos)).mpr hs
  have he := (ratio_sq_mono (Nat.cast_nonneg b.lo) (by norm_num : (0:ℝ)<22/7) pi_pos hsl pi_upper)
  unfold Box.sizeLowerAt Box.upperPi
  simp only [Rat.cast_max,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
    Rat.cast_add,Rat.cast_one]
  exact max_le (by exact_mod_cast hn) (max_le (by exact_mod_cast (show aspect*b.kLo≤n from (Nat.mul_le_mul_left aspect hkl).trans ha))
    ((add_le_add (le_refl (1:ℝ)) he).trans hh))

theorem box_size {b : Box} {n k : ℕ} {s r : ℝ} (hn : 251 ≤ n) (ha : 20*k ≤ n)
    (hbox : b.Contains k s) (hr : 0 < r) (hrsq : r^2=s^2+π^2)
    (hm : 1 ≤ (n:ℝ)*(π/r)^2) : (b.sizeLower:ℝ) ≤ n :=
  box_size_at hn ha hbox hr hrsq hm

theorem box_radial_at {b : Box} {n p sizeFloor aspect : ℕ} {s r W : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s)
    (hr : 0 < r) (hW : 0 < W) (hrsq : r^2=s^2+π^2) (hWsq : W^2=s^2+((p:ℝ)*π)^2)
    (hhi : s ≤ (b.hi:ℝ)) (hn : (b.sizeLowerAt sizeFloor aspect:ℝ) ≤ n) :
    (r/W)^n ≤ exp (-(b.geometricAt p sizeFloor aspect:ℝ)) := by
  have hπ2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤157/50) pi_lower 2
  have hs2 := pow_le_pow_left₀ hs hhi 2
  have hσ : (b.sigma:ℝ) ≤ (π/r)^2 := by
    unfold Box.sigma Box.lowerPi
    push_cast
    rw [div_pow π r 2,hrsq,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs2 (sq_nonneg (157/50:ℝ)),
      mul_le_mul_of_nonneg_right hπ2 (sq_nonneg (b.hi:ℝ))]
  have hσ0 : 0 ≤ (b.sigma:ℝ) := by unfold Box.sigma Box.lowerPi; push_cast; positivity
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : 0 ≤ (p:ℝ)^2-1 := by nlinarith only [sq_nonneg ((p:ℝ)-1),hpR]
  let u : ℝ := ((p:ℝ)^2-1)*(b.sigma:ℝ)
  have hu : 0 ≤ u := mul_nonneg hp2 hσ0
  have huW : 1+u ≤ (W/r)^2 := by
    have he : (W/r)^2 = 1+((p:ℝ)^2-1)*(π/r)^2 := by
      rw [div_pow,hWsq,div_pow]
      field_simp [hr.ne']
      rw [hrsq]
      ring
    rw [he]
    exact add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hσ hp2)
  have hu1 : 0 < 1+u := by linarith only [hu]
  have hlog : 2*u/(u+2) ≤ log (1+u) := le_log_one_add_of_nonneg hu
  have hlogLo := hlog.trans ((log_le_log_iff hu1 (sq_pos_of_pos (div_pos hW hr))).mpr huW)
  have hlogr : log ((W/r)^2) = -(2*log (r/W)) := by
    rw [log_pow,log_div hW.ne' hr.ne',log_div hr.ne' hW.ne']
    push_cast
    ring
  rw [hlogr] at hlogLo
  have hL := mul_le_mul_of_nonneg_left hlogLo (Nat.cast_nonneg (α:=ℝ) n)
  have hN := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*u/(u+2) by positivity)
  apply (log_le_log_iff (pow_pos (div_pos hr hW) _) (exp_pos _)).mp
  rw [log_pow,log_exp]
  unfold Box.geometricAt
  push_cast
  change (n:ℝ)*log (r/W) ≤ -((b.sizeLowerAt sizeFloor aspect:ℝ)*u/(2+u))
  have he : (b.sizeLowerAt sizeFloor aspect:ℝ)*u/(2+u) = (b.sizeLowerAt sizeFloor aspect:ℝ)*(2*u/(u+2))/2 := by
    rw [add_comm 2 u]
    ring
  rw [he]
  nlinarith only [hL,hN]

theorem box_radial {b : Box} {n p : ℕ} {s r W : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s)
    (hr : 0 < r) (hW : 0 < W) (hrsq : r^2=s^2+π^2) (hWsq : W^2=s^2+((p:ℝ)*π)^2)
    (hhi : s ≤ (b.hi:ℝ)) (hn : (b.sizeLower:ℝ) ≤ n) :
    (r/W)^n ≤ exp (-(b.geometric p:ℝ)) :=
  box_radial_at (sizeFloor := 251) (aspect := 20) hp hs hr hW hrsq hWsq hhi hn

/-- The radius majorant uses the tighter of the actual pole height and
the enclosing disk. The rounded exponent is a natural power. -/
theorem box_vertical {b : Box} {k p : ℕ} {s r W : ℝ} (hb : b.Admissible) (hbox : b.Contains k s)
    (hW : 0 < W) (hr : r^2=s^2+π^2) (hw : W^2=s^2+((p:ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) :
    (W/s)^(k-1) ≤ (1+(b.verticalSq p:ℝ))^(b.kHi/2) := by
  obtain ⟨hK,_,_,hl,_,_⟩ := hb
  obtain ⟨hkl,hkh,hsl,_⟩ := hbox
  have hL : (0:ℝ) < b.lo := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := hL.trans_le hsl
  have hsW : s ≤ W := le_of_sq_le_sq (by nlinarith only [hw,sq_nonneg ((p:ℝ)*π)]) hW.le
  have hW1 : 1 ≤ W/s := (one_le_div hs).mpr hsW
  have hpow : (W/s)^2 ≤ 1+((p:ℝ)*(22/7)/(b.lo:ℝ))^2 := by
    have he : (W/s)^2=1+((p:ℝ)*π/s)^2 := by
      rw [div_pow,div_pow,hw]
      field_simp
    rw [he]
    exact add_le_add (le_refl (1:ℝ)) (ratio_sq_mono (by positivity) hs hL
      (mul_le_mul_of_nonneg_left pi_upper (Nat.cast_nonneg _)) hsl)
  have hcapPow := pow_le_pow_left₀ hW.le hcap 2
  rw [mul_pow,shift_sq (show 0<k by omega)] at hcapPow
  have he : (r/s)^2=1+(π/s)^2 := by
    rw [div_pow,div_pow,hr]
    field_simp
  have hrSq : (r/s)^2 ≤ 1+((22/7:ℝ)/(b.lo:ℝ))^2 := by
    rw [he]
    exact add_le_add (le_refl (1:ℝ)) (ratio_sq_mono pi_pos.le hs hL pi_upper hsl)
  have hShift := add_le_add (le_refl (1:ℝ)) (shift_antitone (show 0<b.kLo by omega) hkl)
  have hcap' : (W/s)^2 ≤ (1+(6/(b.kLo:ℝ)+9/(b.kLo:ℝ)^2))*(1+((22/7:ℝ)/(b.lo:ℝ))^2) := by
    have hi : (W/s)^2 ≤ (1+(6/(k:ℝ)+9/(k:ℝ)^2))*(r/s)^2 := by
      rw [div_pow W s 2,div_pow r s 2,←mul_div_assoc]
      exact div_le_div_of_nonneg_right hcapPow (sq_nonneg s)
    exact hi.trans (mul_le_mul hShift hrSq (sq_nonneg _) (by positivity))
  have hbase : (W/s)^2 ≤ 1+(b.verticalSq p:ℝ) := by
    unfold Box.verticalSq Box.shift Box.upperPi
    rw [Rat.cast_min]
    push_cast
    have hh : (W/s)^2-1 ≤ min (((p:ℝ)*(22/7)/(b.lo:ℝ))^2)
        ((1+(6/(b.kLo:ℝ)+9/(b.kLo:ℝ)^2))*(1+((22/7:ℝ)/(b.lo:ℝ))^2)-1) :=
      le_min (by linarith only [hpow]) (by linarith only [hcap'])
    linarith only [hh]
  calc
    _ ≤ (W/s)^(2*(b.kHi/2)) := pow_le_pow_right₀ hW1 (by omega)
    _ = ((W/s)^2)^(b.kHi/2) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hbase _

#print axioms minor_box_domain
#print axioms box_support
#print axioms box_size_at
#print axioms box_size
#print axioms box_radial_at
#print axioms box_radial
#print axioms box_vertical
end OpenMathResearch.IntermediateMinorPoles
