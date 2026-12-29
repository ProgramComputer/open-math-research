import Horizons

namespace Dedicated

private theorem margin {a b f u e : ℝ} (ha : 1525693000 ≤ a)
    (hb : a/70000000 - 101003/111003*e ≤ b)
    (hu : u ≤ 111003 * 13635 / 70000000) (he : 0 ≤ e) (hf : b ≤ f) :
    u + 2433419/14000000 ≤ f + e := by linarith

theorem priority_after (n : ℕ) (π : Rule) (hp : feasible π) (ha : (π start).1 = 1) :
    value witness start + 2433419/14000000 ≤ value π start + err n := by
  have hfirst : (1525693000 : ℝ) ≤ num start (π start) lo := by
    exact_mod_cast first_lower _ (hp start) ha
  have h : step start (π start) (fun y => scale lo y - err n) ≤
      horizon π (n+1) start :=
    mon start (π start) (iterate π hp n)
  rw [shift, scaled] at h
  have hupper := up_value start
  rw [scale, show hi start = 13635 by decide +kernel] at hupper
  have hf : (horizon π (n+1) start) ≤ value π start :=
    le_csSup (bounded_totals π start) (show _ ∈ totals π start from ⟨n+1,rfl⟩)
  rw [Nat.cast_ofNat] at hupper
  have he : 0 ≤ err n := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  exact margin hfirst h hupper he hf

theorem priority_loss (π : Rule) (hp : feasible π) (ha : (π start).1 = 1) :
    value witness start + 2433419/14000000 ≤ value π start := by
  by_contra! h
  let δ := value witness start + 2433419/14000000 - value π start
  have hd : 0 < δ/24 := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (show (15:ℝ)/16 < 1 by norm_num)
  have small_err : err n < δ := by
    unfold err
    linarith only [hn]
  have lower := priority_after n π hp ha
  exact small_err.not_ge (sub_le_iff_le_add'.mpr lower)

theorem resolution : Claim := by
  exact ⟨by decide, by norm_num, rates, fun π _ => bounded_totals π,
    witness, legal_w, priority_loss⟩

end Dedicated

#print axioms Dedicated.resolution
