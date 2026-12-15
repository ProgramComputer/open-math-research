import VerticalChord
import VerticalStatement

open Finset
namespace Vertical
variable {p : ℕ} [Fact p.Prime]

private theorem third_ordinate {A b x u y v m z : ZMod p}
    (hx : y^2 = cubic A x + b) (hu : v^2 = cubic A u + b)
    (hne : x ≠ u) (hm : m = (v-y)/(u-x)) (hz : z = m^2-x-u) :
    (m*(x-z)-y)^2 = z^3 + A*z + b := by
  unfold cubic at hx hu
  have hs := (eq_div_iff (sub_ne_zero.mpr hne.symm)).mp hm
  have hq : u^2+u*x+x^2+A = m*(v+y) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
    rw [← mul_assoc, mul_comm (u-x) m, hs]
    linear_combination hx - hu
  have hk : 2*m*y = u^2 + u*x + x^2 + A - m^2*(u-x) := by
    rw [hq, pow_two m, mul_assoc m m, hs]
    ring
  linear_combination hx - (x-z)*hk + (x-z)*(z-u)*hz

theorem actual_target {A b : ZMod p} {S : Finset (ZMod p)} {t : ZMod p × ZMod p}
    (ht : t ∈ chordPair A b S) :
    third A b t ∈ (Prescribed.targets A b S).image Prod.fst := by
  classical
  obtain ⟨hx,hu,hn⟩ := pair_info ht
  have hne : t.1 ≠ t.2 := fun h => hn (congrArg (cubic A) h)
  have hm : slope A b t = (ordinate A b t.2 - ordinate A b t.1)/(t.2-t.1) := by
    rw [slope, ← neg_sub (ordinate A b t.2), ← neg_sub t.2, neg_div_neg_eq]
  have hz : third A b t = slope A b t ^ 2 - t.1 - t.2 := by unfold third; ring
  refine mem_image.mpr ⟨(third A b t,slope A b t*(t.1-third A b t)-ordinate A b t.1),?_,rfl⟩
  unfold Prescribed.targets
  refine mem_filter.mpr ⟨mem_univ _, third_ordinate (ord_spec hx) (ord_spec hu) hne hm hz, t.1,
    (mem_filter.mp hx).1, t.2, (mem_filter.mp hu).1, hne, ordinate A b t.1,
    ordinate A b t.2, ord_spec hx, ord_spec hu, ?_, ?_⟩
  · exact hz.trans (by rw [hm])
  · dsimp
    rw [← hm]

end Vertical
