import SixGrow

namespace Six
open Polynomial
open scoped Classical
noncomputable section

/-- Closed components get their weight now. The continuation f handles
the components still touching one of the two distinguished sites. -/
def weight (s : ℕ) (f : State → Poly) (x y : Site) (A : Piece) : Poly :=
  if Small s (blocks A) then X ^ (rest A x y).card * f (observe A x y) else 0

theorem weight_flip (s : ℕ) (f : State → Poly) (x y : Site) (A : Piece) :
    weight s f x y A = weight s (fun v => f v.flip) y x A := by
  unfold weight
  rw [observe_flip A y x, rest_comm A x y]

theorem weight_finish (s : ℕ) (x y : Site) (A : Piece) :
    weight s (future s 0) x y A = if Small s (blocks A) then X^(blocks A).card else 0 := by
  simp only [weight, future, ← pow_add, ← finish_count]

theorem weight_link (s : ℕ) (f : State → Poly) (x y : Site) (A : Piece) (he : (x,y) ∉ A) :
    weight s f x y A + weight s f x y (insert (x,y) A) =
      weight s (bridge s f) x y A := by
  obtain ⟨hu,hr,hc⟩ := growth_link he s
  simp only [weight, small_insert, bridge, accept, hu, hr, hc]
  by_cases h : Small s (blocks A)
  · by_cases hm : (merged A x y).card ≤ s <;> simp [h,hm,mul_add]
  · simp [h]

theorem weight_move (s : ℕ) (f : State → Poly) (x y z : Site) (A : Piece)
    (hyx : y ≠ x) (hyz : y ≠ z) (hz : ¬ usesSite A z) :
    weight s f z y A + weight s f z y (insert (x,z) A) =
      weight s (move s f) x y A := by
  obtain ⟨hu,hr⟩ := forget hz x y
  simp only [weight, small_insert, move, accept, hu, hr, rail_state hyx hyz hz, rail_rest hyx hyz hz]
  by_cases h : Small s (blocks A)
  · simp only [rail_cap s h hz x y]
    by_cases hm : (merged A x z).card ≤ s <;> simp [h,hm,mul_add,pow_add,mul_assoc]
  · simp [h]

end
end Six
