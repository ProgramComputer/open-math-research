import IntermediateColorLower

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real

/-- The intermediate central-coefficient lower bound absorbs the scalar
binomial-grid budget and the word-error scale. -/
theorem original_intermediate_grid_scalar {n k p q : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hlo : 4*k ≤ n) (hhi : n ≤ 20*k)
    (hp : 0 < p) (hq : 0 < q) (hmesh : 4*p^2 ≤ n)
    (hrank : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let α := (enumerator n k).coeff q/(q:ℝ)^n
    0 < α ∧
    (p:ℝ)/((n:ℝ)+1)+(47/100:ℝ)/sqrt (k:ℝ)+1/1000000 < (46/100:ℝ)*α ∧
    (1/1000000:ℝ) < (1/1000:ℝ)*α := by
  let v := sqrt (n:ℝ)
  let u := sqrt (k:ℝ)
  let ε : ℝ := 1/1000000
  let α := (enumerator n k).coeff q/(q:ℝ)^n
  let D : ℝ := 1+(8/3:ℝ)*((k:ℝ)*q/n)
  let R : ℝ := 1+(51/50:ℝ)*((k:ℝ)/v)
  let B : ℝ := (p:ℝ)/((n:ℝ)+1)+(47/100:ℝ)/u+ε
  let U : ℝ := (1:ℝ)/(2*v)+(47/100:ℝ)/u+ε
  change 0 < α ∧ B < (46/100:ℝ)*α ∧ ε < (1/1000:ℝ)*α
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ 10000 := by exact_mod_cast hN.le
  have hk' : (50:ℝ) ≤ k := by exact_mod_cast (show 50≤k by omega)
  have hlo' : 4*(k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hlo
  have hp' : 4*(p:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hmesh
  have hv2 : v^2=(n:ℝ) := sq_sqrt hn0.le
  have hu2 : u^2=(k:ℝ) := sq_sqrt (by positivity)
  have hv31 : (31:ℝ) ≤ v := by
    apply (le_sqrt (by norm_num) hn0.le).2
    linarith only [hn']
  have hu7 : (7:ℝ) ≤ u := by
    apply (le_sqrt (by norm_num) (by positivity)).2
    linarith only [hk']
  have hv : 0 < v := by linarith only [hv31]
  have hu : 0 < u := by linarith only [hu7]
  have hv100 : v ≤ 100 := le_of_sq_le_sq (by nlinarith only [hv2,hN']) (by norm_num)
  have h2u : 2*u ≤ v := le_of_sq_le_sq (by nlinarith only [hu2,hv2,hlo']) hv.le
  have h2p : 2*(p:ℝ) ≤ v := le_of_sq_le_sq (by nlinarith only [hp',hv2]) hv.le
  have hqfloor : ((q:ℕ):ℝ) ≤ (7/20:ℝ)*v+1 := by
    have hf : ((⌊(7/20:ℝ)*v⌋₊:ℕ):ℝ) ≤ (7/20:ℝ)*v := Nat.floor_le (by positivity)
    have hc : (q:ℝ) ≤ ((⌊(7/20:ℝ)*v⌋₊:ℕ):ℝ)+1 := by
      exact_mod_cast hrank
    linarith only [hf,hc]
  have hqv : (q:ℝ) ≤ (153/400:ℝ)*v := by linarith only [hqfloor,hv31]
  have hkv : (k:ℝ)/v ≤ 25 := (div_le_iff₀ hv).2 (by
    nlinarith only [hlo',hv2,mul_nonneg hv.le (sub_nonneg.mpr hv100)])
  have hkn : (k:ℝ)/(n:ℝ) ≤ 1/4 := (div_le_iff₀ hn0).2 (by linarith only [hlo'])
  have huv : u/v ≤ 1/2 := (div_le_iff₀ hv).2 (by linarith only [h2u])
  have hmesh' : (p:ℝ)/((n:ℝ)+1) ≤ (1:ℝ)/(2*v) := by
    calc
      _ ≤ (v/2)/((n:ℝ)+1) :=
        div_le_div_of_nonneg_right (by linarith only [h2p]) (by positivity)
      _ ≤ (v/2)/(n:ℝ) := div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
      _ = _ := by rw [←hv2]; field_simp [hv.ne']
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR : D ≤ R := by
    have hterm : (k:ℝ)*q/n ≤ (153/400:ℝ)*((k:ℝ)/v) := by
      calc
        _ ≤ ((k:ℝ)*((153/400:ℝ)*v))/(n:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqv (by positivity)) hn0.le
        _ = _ := by rw [←hv2]; field_simp [hv.ne']
    dsimp only [D,R]
    linarith only [hterm]
  have hR27 : R ≤ 27 := by dsimp only [R]; linarith only [hkv]
  have hU : B ≤ U := by dsimp only [B,U]; linarith only [hmesh']
  have hB0 : 0 ≤ B := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp
    dsimp only [B,ε]
    positivity
  have hR0 : 0 ≤ R := hD.le.trans hR
  have hproduct : U*R =
      1/(2*v)+(47/100:ℝ)/u+ε+(51/100:ℝ)*((k:ℝ)/n)+
        (2397/5000:ℝ)*(u/v)+ε*(51/50:ℝ)*((k:ℝ)/v) := by
    dsimp only [U,R]
    rw [←hv2,←hu2]
    field_simp [hv.ne',hu.ne']
    ring
  have hv62 : (1:ℝ)/(2*v) ≤ 1/62 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hv31])
  have hu700 : (47/100:ℝ)/u ≤ 47/700 := by
    calc
      _ ≤ (47/100:ℝ)/7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu7
      _ = _ := by norm_num
  have hbudget : U*R < (46/100:ℝ)*(99/100) := by
    rw [hproduct]
    dsimp only [ε]
    linarith only [hv62,hu700,hkn,huv,hkv]
  have hlow := original_intermediate_front_alpha_lower_at_rank
    hn hN.le hq hlo (by omega : n ≤ 21*k) hrank
  change 99/(100*D) ≤ α at hlow
  have hscaled : (99/100:ℝ) ≤ α*D := by
    have h := (div_le_iff₀ (show (0:ℝ) < 100*D by positivity)).1 hlow
    nlinarith only [h]
  have hα : 0 < α :=
    pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 99/100).trans_le hscaled) hD.le
  refine ⟨hα,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hD.le
    calc
      B*D ≤ B*R := mul_le_mul_of_nonneg_left hR hB0
      _ ≤ U*R := mul_le_mul_of_nonneg_right hU hR0
      _ < (46/100:ℝ)*(99/100) := hbudget
      _ ≤ (46/100:ℝ)*α*D := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hscaled (by norm_num)
  · apply lt_of_mul_lt_mul_right _ hD.le
    calc
      ε*D ≤ ε*27 := mul_le_mul_of_nonneg_left (hR.trans hR27) (by positivity)
      _ < (1/1000:ℝ)*(99/100) := by norm_num [ε]
      _ ≤ (1/1000:ℝ)*α*D := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hscaled (by norm_num)

#print axioms original_intermediate_grid_scalar
end RepositoryQuotientAudit
