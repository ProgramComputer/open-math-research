import EvenAux

noncomputable section
namespace CellAverage

theorem odd_at_unit {i : ℕ} {y : ℝ} (h : |y|=1) (odd : i%2=1) : y^i = y := by
  have e : Even (i-1) := Nat.even_iff.mpr (by omega)
  calc
    _ = y^(i-1)*y := by rw [← pow_succ,show i-1+1=i by omega]
    _ = y := by rw [← e.pow_abs,h,one_pow,one_mul]

theorem odd_tilt {i : ℕ} (d : ℝ) {y : ℝ} (h : |y|=1) (odd : i%2=1) :
    rowVal (tilted i d) y = y := by
  have p : rowVal (legendre i) y = y := by
    refine Eq.trans (leg_parity i _ (fun _ => y) (fun _ e => odd_at_unit h (e.trans odd))) ?_
    simpa [leg_normalized] using (leg_degree i).row.scale y (fun _ => 1)
  have t : rowVal (legD i) y = y*capacity i := by
    refine Eq.trans (leg_parity (i+1) _ (fun j => y*(j:ℝ)) ?_) ?_
    · intro j e
      by_cases jz : j=0
      · simp [jz]
      dsimp only
      rw [odd_at_unit h (show (j-1)%2=1 by omega),mul_comm]
    rw [(leg_degree _).row.scale,leg_derivative]
  change (1-d*capacity i)*rowVal (legendre i) y+d*rowVal (legD i) y = y
  rw [p,t]; ring

theorem even_value {n : ℕ} (c d e x : ℝ) {y : ℝ} (h : |y|=1) (even : n%2=0) :
    val (evenAux n c d e) x y =
    y*(1-(1-e)*rowVal (tilted n c) x-e*rowVal (tilted (n-2) c) x) := by
  have vr : Row rowVar := (row_atom (i:=1) le_rfl).row
  unfold val evenAux
  rw [tensor_value (tilted_degree n c).row vr (fun i => x^i) (fun j => y^j),
      tensor_value (tilted_degree (n-2) c).row (tilted_degree 3 d).row
        (fun i => x^i) (fun j => y^j)]
  change val (rowYPoly (tilted (n+1) d)) x y -
    (1-e)*(rowVal (tilted n c) x * y^1) -
    e*(rowVal (tilted (n-2) c) x * rowVal (tilted 3 d) y) = _
  rw [rowY_val,odd_tilt d h (by omega : (n+1)%2=1),odd_tilt d h (by decide : 3%2=1),pow_one]
  ring

end CellAverage
