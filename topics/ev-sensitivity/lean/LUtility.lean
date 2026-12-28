import EDeriv

/-! Supporting prices in aggregate variables. -/
noncomputable section
namespace Sens
open EV

def welfare (z x : ℝ) := z * utility (x/z)

def Supported (k z x : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ z →
    welfare z q - welfare z x ≤ k*(q-x) ∧
    (welfare z q - welfare z x = k*(q-x) → q = x)

theorem at_price {k z x : ℝ} (hk : 0 < k) (hx : 0 < x) (hz : z = x*k^2) :
    Supported k z x := by
  have hp : 0 < z := hz.symm ▸ mul_pos hx (pow_pos hk _)
  have eq : x/z = (1/k)^2 := by rw [hz]; field_simp
  have hr : root (x/z) = 1/k := by rw [eq]; exact root_sq (one_div_pos.mpr hk).le
  intro q hq _
  have g := (root_spec (div_nonneg hq hp.le)).2
  have gx := (root_spec (div_nonneg hx.le hp.le)).2
  have b : k * (q-x) - (welfare z q - welfare z x) =
      (k*z)*(root (q/z)-root (x/z))^2 := by
    unfold welfare utility
    have hq' : z * root (q/z)^2 = q := by rw [g]; field_simp
    have hx' : z * root (x/z)^2 = x := by rw [gx]; field_simp
    have h : k * root (x/z) = 1 := by rw [hr]; field_simp
    calc
      _ = k * (z * root (q/z)^2 - z * root (x/z)^2) -
          (k * root (x/z)) * (z*(2*root (q/z))-z*(2*root (x/z))) := by
            rw [hq', hx', h, one_mul]
      _ = _ := by ring
  refine ⟨sub_nonneg.mp (b.symm ▸ mul_nonneg (mul_pos hk hp).le (sq_nonneg _)), ?_⟩
  intro he
  by_contra hne
  have hn : root (q/z) - root (x/z) ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,gx] at g
    exact hne ((div_left_inj₀ hp.ne').mp g.symm)
  linarith only [he,b,mul_pos (mul_pos hk hp) (sq_pos_of_ne_zero hn)]

theorem at_cap {k z : ℝ} (hz : 0 < z) (hk : k ≤ 1) : Supported k z z := by
  intro q hq hq'
  obtain ⟨b,e⟩ := at_price (show (0:ℝ) < 1 by norm_num) hz (by simp : z = z*1^2) q hq hq'
  have v := mul_le_mul_of_nonpos_right hk (sub_nonpos.mpr hq')
  exact ⟨b.trans v, fun h => e (le_antisymm b (v.trans h.ge))⟩

end Sens
