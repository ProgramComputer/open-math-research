import Endpoints
import Support

namespace Tilt

theorem resolution : Claim := by
  intro p q u v t h j hne ht ht'
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := mix_open h j hne ht ht'
  have hw := ready_point h
  have hz := ready_point j
  have hc := cap_mix hw hz hne ht ht'
  let x := (1-t)*p + t*u
  let y := (1-t)*q + t*v
  have hv : Valid |1-x-y| |x-y| := by
    refine hw.mix hz ht ht' ?_ ?_
    · rw [show 1-x-y = (1-t)*(1-p-q) + t*(1-u-v) by unfold x y; ring]
      exact mix_abs ht ht' _ _
    · rw [show x-y = (1-t)*(p-q) + t*(u-v) by unfold x y; ring]
      exact mix_abs ht ht' _ _
  refine ⟨hx,hx',hy,hy',Or.inr (Or.inr ⟨hx,hx',hy,hy',?_,?_,fun _ => hc.le⟩),hc⟩
  · intro hl
    apply (interval_iff hx hx' hy hy' hl).mpr
    change x + y < 1 at hl
    rw [abs_of_pos (show 0 < 1-x-y by linarith)] at hv
    exact hv
  · intro hr
    change 1 < x + y at hr
    change intervalTest (1-x) (1-y)
    apply (interval_iff (sub_pos.mpr hx') (sub_lt_self _ hx) (sub_pos.mpr hy')
      (sub_lt_self _ hy) (show (1-x)+(1-y)<1 by linarith)).mpr
    rw [abs_of_neg (show 1-x-y < 0 by linarith)] at hv
    change Valid (1-(1-x)-(1-y)) |1-x-(1-y)|
    rw [show 1-(1-x)-(1-y) = -(1-x-y) by ring, show 1-x-(1-y) = -(x-y) by ring,
      abs_neg]
    exact hv

#print axioms resolution
end Tilt
