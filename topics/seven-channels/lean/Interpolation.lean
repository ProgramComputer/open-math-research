import Expectation

/-! Reduce the identity for arbitrary beliefs to its Boolean vertices. -/
noncomputable section
namespace Channels
set_option maxHeartbeats 1200000

theorem interpolate (v : Table) (C G : ℝ)
    (h : ∀ a b c d e f g, defect v C G (bit a) (bit b) (bit c) (bit d)
      (bit e) (bit f) (bit g) = 0) (a b c d e f g : ℝ) :
    defect v C G a b c d e f g = 0 := by
  refine extend_zero (fun z => defect v C G z b c d e f g) ?_ ?_ a
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    exact flat_times (flat_scale μ flat_id) _
    exact flat_times (flat_sub (flat_const 1) flat_id) _
    exact flat_times (flat_scale (1-μ) flat_id) _
    apply flat_add (flat_const G)
    exact flat_mix flat_id _
  intro i0
  refine extend_zero (fun z => defect v C G (bit i0) z c d e f g) ?_ ?_ b
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    apply flat_inside
    intro b5
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    apply flat_inside
    intro b5
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    exact flat_mix flat_id _
  intro i1
  refine extend_zero (fun z => defect v C G (bit i0) (bit i1) z d e f g) ?_ ?_ c
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    exact flat_mix flat_id _
  intro i2
  refine extend_zero (fun z => defect v C G (bit i0) (bit i1) (bit i2) z e f g) ?_ ?_ d
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    exact flat_mix flat_id _
  intro i3
  refine extend_zero (fun z => defect v C G (bit i0) (bit i1) (bit i2) (bit i3) z f g) ?_ ?_ e
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    exact flat_mix flat_id _
  intro i4
  refine extend_zero (fun z => defect v C G (bit i0) (bit i1) (bit i2) (bit i3) (bit i4) z g) ?_ ?_ f
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    apply flat_inside
    intro b0
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    exact flat_mix flat_id _
  intro i5
  refine extend_zero (fun z => defect v C G (bit i0) (bit i1) (bit i2) (bit i3) (bit i4) (bit i5) z) ?_ ?_ g
  · simp only [defect, val]
    apply flat_sub
    apply flat_add
    apply flat_add
    apply flat_scale
    apply flat_add (flat_const C)
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    exact flat_mix flat_T _
    apply flat_scale
    apply flat_inside
    intro b0
    exact flat_mix flat_T _
    apply flat_add (flat_const G)
    apply flat_inside
    intro b0
    apply flat_inside
    intro b1
    apply flat_inside
    intro b2
    apply flat_inside
    intro b3
    apply flat_inside
    intro b4
    apply flat_inside
    intro b5
    exact flat_mix flat_id _
  intro i6
  exact h i0 i1 i2 i3 i4 i5 i6

end Channels
end
