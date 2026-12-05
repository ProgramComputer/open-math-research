import LadderPoly
open Polynomial
namespace Ladder
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
noncomputable section

structure Vec where
  c0 : Co
  c1 : Co
  c2 : Co
  c3 : Co
  c4 : Co
  c5 : Co
  c6 : Co
  c7 : Co
  c8 : Co
  c9 : Co
  c10 : Co
  c11 : Co
  c12 : Co
  c13 : Co
  c14 : Co
  c15 : Co
  c16 : Co
  c17 : Co
  c18 : Co
  c19 : Co
  c20 : Co
  c21 : Co
  c22 : Co
  c23 : Co
  c24 : Co
  c25 : Co
  c26 : Co
  c27 : Co
  c28 : Co
  c29 : Co
  c30 : Co
  c31 : Co
  c32 : Co
  c33 : Co
  c34 : Co
  c35 : Co
  c36 : Co
  c37 : Co
  c38 : Co
  c39 : Co
  c40 : Co
  c41 : Co
  c42 : Co
  c43 : Co
  c44 : Co
def minor (f : ℕ → ℝ) (n i j : ℕ) := f (n+i+1)*f (n+j) - f (n+i)*f (n+j+1)
def act (v : Vec) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
    ev x v.c0 * minor f n 0 1 +
    ev x v.c1 * minor f n 0 2 +
    ev x v.c2 * minor f n 0 3 +
    ev x v.c3 * minor f n 0 4 +
    ev x v.c4 * minor f n 0 5 +
    ev x v.c5 * minor f n 0 6 +
    ev x v.c6 * minor f n 0 7 +
    ev x v.c7 * minor f n 0 8 +
    ev x v.c8 * minor f n 0 9 +
    ev x v.c9 * minor f n 1 2 +
    ev x v.c10 * minor f n 1 3 +
    ev x v.c11 * minor f n 1 4 +
    ev x v.c12 * minor f n 1 5 +
    ev x v.c13 * minor f n 1 6 +
    ev x v.c14 * minor f n 1 7 +
    ev x v.c15 * minor f n 1 8 +
    ev x v.c16 * minor f n 1 9 +
    ev x v.c17 * minor f n 2 3 +
    ev x v.c18 * minor f n 2 4 +
    ev x v.c19 * minor f n 2 5 +
    ev x v.c20 * minor f n 2 6 +
    ev x v.c21 * minor f n 2 7 +
    ev x v.c22 * minor f n 2 8 +
    ev x v.c23 * minor f n 2 9 +
    ev x v.c24 * minor f n 3 4 +
    ev x v.c25 * minor f n 3 5 +
    ev x v.c26 * minor f n 3 6 +
    ev x v.c27 * minor f n 3 7 +
    ev x v.c28 * minor f n 3 8 +
    ev x v.c29 * minor f n 3 9 +
    ev x v.c30 * minor f n 4 5 +
    ev x v.c31 * minor f n 4 6 +
    ev x v.c32 * minor f n 4 7 +
    ev x v.c33 * minor f n 4 8 +
    ev x v.c34 * minor f n 4 9 +
    ev x v.c35 * minor f n 5 6 +
    ev x v.c36 * minor f n 5 7 +
    ev x v.c37 * minor f n 5 8 +
    ev x v.c38 * minor f n 5 9 +
    ev x v.c39 * minor f n 6 7 +
    ev x v.c40 * minor f n 6 8 +
    ev x v.c41 * minor f n 6 9 +
    ev x v.c42 * minor f n 7 8 +
    ev x v.c43 * minor f n 7 9 +
    ev x v.c44 * minor f n 8 9
def step (v : Vec) : Vec := ⟨
  (mul [0,0,0,0,0,1] v.c8),
  (mul [0,0,0,0,0,1] v.c16),
  (mul [0,0,0,0,0,1] v.c23),
  (mul [0,0,0,0,0,1] v.c29),
  (mul [0,0,0,0,0,1] v.c34),
  (mul [0,0,0,0,0,1] v.c38),
  (mul [0,0,0,0,0,1] v.c41),
  (mul [0,0,0,0,0,1] v.c43),
  (mul [0,0,0,0,0,1] v.c44),
  (add v.c0 (add (mul [0,0,0,0,2] v.c8) (mul [] v.c16))),
  (add v.c1 (add (mul [0,0,0,2,4,1] v.c8) (mul [] v.c23))),
  (add v.c2 (add (mul [0,0,0,9,-2] v.c8) (mul [] v.c29))),
  (add v.c3 (add (mul [0,0,-2,11,-1] v.c8) (mul [] v.c34))),
  (add v.c4 (add (mul [0,-1,-1,4] v.c8) (mul [] v.c38))),
  (add v.c5 (add (mul [0,-7,4,1] v.c8) (mul [] v.c41))),
  (add v.c6 (add (mul [0,-13] v.c8) (mul [] v.c43))),
  (add v.c7 (add (mul [1,-2] v.c8) (mul [] v.c44))),
  (add v.c9 (add (mul [0,0,0,2,4,1] v.c16) (mul [0,0,0,0,-2] v.c23))),
  (add v.c10 (add (mul [0,0,0,9,-2] v.c16) (mul [0,0,0,0,-2] v.c29))),
  (add v.c11 (add (mul [0,0,-2,11,-1] v.c16) (mul [0,0,0,0,-2] v.c34))),
  (add v.c12 (add (mul [0,-1,-1,4] v.c16) (mul [0,0,0,0,-2] v.c38))),
  (add v.c13 (add (mul [0,-7,4,1] v.c16) (mul [0,0,0,0,-2] v.c41))),
  (add v.c14 (add (mul [0,-13] v.c16) (mul [0,0,0,0,-2] v.c43))),
  (add v.c15 (add (mul [1,-2] v.c16) (mul [0,0,0,0,-2] v.c44))),
  (add v.c17 (add (mul [0,0,0,9,-2] v.c23) (mul [0,0,0,-2,-4,-1] v.c29))),
  (add v.c18 (add (mul [0,0,-2,11,-1] v.c23) (mul [0,0,0,-2,-4,-1] v.c34))),
  (add v.c19 (add (mul [0,-1,-1,4] v.c23) (mul [0,0,0,-2,-4,-1] v.c38))),
  (add v.c20 (add (mul [0,-7,4,1] v.c23) (mul [0,0,0,-2,-4,-1] v.c41))),
  (add v.c21 (add (mul [0,-13] v.c23) (mul [0,0,0,-2,-4,-1] v.c43))),
  (add v.c22 (add (mul [1,-2] v.c23) (mul [0,0,0,-2,-4,-1] v.c44))),
  (add v.c24 (add (mul [0,0,-2,11,-1] v.c29) (mul [0,0,0,-9,2] v.c34))),
  (add v.c25 (add (mul [0,-1,-1,4] v.c29) (mul [0,0,0,-9,2] v.c38))),
  (add v.c26 (add (mul [0,-7,4,1] v.c29) (mul [0,0,0,-9,2] v.c41))),
  (add v.c27 (add (mul [0,-13] v.c29) (mul [0,0,0,-9,2] v.c43))),
  (add v.c28 (add (mul [1,-2] v.c29) (mul [0,0,0,-9,2] v.c44))),
  (add v.c30 (add (mul [0,-1,-1,4] v.c34) (mul [0,0,2,-11,1] v.c38))),
  (add v.c31 (add (mul [0,-7,4,1] v.c34) (mul [0,0,2,-11,1] v.c41))),
  (add v.c32 (add (mul [0,-13] v.c34) (mul [0,0,2,-11,1] v.c43))),
  (add v.c33 (add (mul [1,-2] v.c34) (mul [0,0,2,-11,1] v.c44))),
  (add v.c35 (add (mul [0,-7,4,1] v.c38) (mul [0,1,1,-4] v.c41))),
  (add v.c36 (add (mul [0,-13] v.c38) (mul [0,1,1,-4] v.c43))),
  (add v.c37 (add (mul [1,-2] v.c38) (mul [0,1,1,-4] v.c44))),
  (add v.c39 (add (mul [0,-13] v.c41) (mul [0,7,-4,-1] v.c43))),
  (add v.c40 (add (mul [1,-2] v.c41) (mul [0,7,-4,-1] v.c44))),
  (add v.c42 (add (mul [1,-2] v.c43) (mul [0,13] v.c44)))⟩
def Rec (x : ℝ) (f : ℕ → ℝ) : Prop := ∀ n : ℕ, f (n+10) =
  (1-2*x)*f (n+9) - 13*x*f (n+8) - x*(7-4*x-x^2)*f (n+7) -
  x*(1+x-4*x^2)*f (n+6) - x^2*(2-11*x+x^2)*f (n+5) +
  x^3*(9-2*x)*f (n+4) + x^3*(2+4*x+x^2)*f (n+3) +
  2*x^4*f (n+2) - x^5*f n

theorem rec_eval {W : ℕ → ℝ[X]} (h : Rows W) (x : ℝ) :
    Rec x (fun n => (W n).eval (-x)) := by
  intro n
  dsimp only
  rw [h.recur]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat]
  ring

theorem act_step (v : Vec) {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (n : ℕ) :
    act v x f (n+1) = act (step v) x f n := by
  simp only [act, step, ev_add, ev_mul, minor, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  have h7 := h (n+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h7
  rw [h7, h n]
  simp only [ev, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring

def sumV (v w : Vec) (p : Co) : Vec := ⟨add v.c0 (mul p w.c0),
  add v.c1 (mul p w.c1),
  add v.c2 (mul p w.c2),
  add v.c3 (mul p w.c3),
  add v.c4 (mul p w.c4),
  add v.c5 (mul p w.c5),
  add v.c6 (mul p w.c6),
  add v.c7 (mul p w.c7),
  add v.c8 (mul p w.c8),
  add v.c9 (mul p w.c9),
  add v.c10 (mul p w.c10),
  add v.c11 (mul p w.c11),
  add v.c12 (mul p w.c12),
  add v.c13 (mul p w.c13),
  add v.c14 (mul p w.c14),
  add v.c15 (mul p w.c15),
  add v.c16 (mul p w.c16),
  add v.c17 (mul p w.c17),
  add v.c18 (mul p w.c18),
  add v.c19 (mul p w.c19),
  add v.c20 (mul p w.c20),
  add v.c21 (mul p w.c21),
  add v.c22 (mul p w.c22),
  add v.c23 (mul p w.c23),
  add v.c24 (mul p w.c24),
  add v.c25 (mul p w.c25),
  add v.c26 (mul p w.c26),
  add v.c27 (mul p w.c27),
  add v.c28 (mul p w.c28),
  add v.c29 (mul p w.c29),
  add v.c30 (mul p w.c30),
  add v.c31 (mul p w.c31),
  add v.c32 (mul p w.c32),
  add v.c33 (mul p w.c33),
  add v.c34 (mul p w.c34),
  add v.c35 (mul p w.c35),
  add v.c36 (mul p w.c36),
  add v.c37 (mul p w.c37),
  add v.c38 (mul p w.c38),
  add v.c39 (mul p w.c39),
  add v.c40 (mul p w.c40),
  add v.c41 (mul p w.c41),
  add v.c42 (mul p w.c42),
  add v.c43 (mul p w.c43),
  add v.c44 (mul p w.c44)⟩
theorem act_sum (v w : Vec) (p : Co) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act (sumV v w p) x f n = act v x f n + ev x p * act w x f n := by
  simp only [act, sumV, ev_add, ev_mul]
  ring

def same (v w : Vec) : Bool :=
  zeros (add v.c0 (opp w.c0)) &&
  zeros (add v.c1 (opp w.c1)) &&
  zeros (add v.c2 (opp w.c2)) &&
  zeros (add v.c3 (opp w.c3)) &&
  zeros (add v.c4 (opp w.c4)) &&
  zeros (add v.c5 (opp w.c5)) &&
  zeros (add v.c6 (opp w.c6)) &&
  zeros (add v.c7 (opp w.c7)) &&
  zeros (add v.c8 (opp w.c8)) &&
  zeros (add v.c9 (opp w.c9)) &&
  zeros (add v.c10 (opp w.c10)) &&
  zeros (add v.c11 (opp w.c11)) &&
  zeros (add v.c12 (opp w.c12)) &&
  zeros (add v.c13 (opp w.c13)) &&
  zeros (add v.c14 (opp w.c14)) &&
  zeros (add v.c15 (opp w.c15)) &&
  zeros (add v.c16 (opp w.c16)) &&
  zeros (add v.c17 (opp w.c17)) &&
  zeros (add v.c18 (opp w.c18)) &&
  zeros (add v.c19 (opp w.c19)) &&
  zeros (add v.c20 (opp w.c20)) &&
  zeros (add v.c21 (opp w.c21)) &&
  zeros (add v.c22 (opp w.c22)) &&
  zeros (add v.c23 (opp w.c23)) &&
  zeros (add v.c24 (opp w.c24)) &&
  zeros (add v.c25 (opp w.c25)) &&
  zeros (add v.c26 (opp w.c26)) &&
  zeros (add v.c27 (opp w.c27)) &&
  zeros (add v.c28 (opp w.c28)) &&
  zeros (add v.c29 (opp w.c29)) &&
  zeros (add v.c30 (opp w.c30)) &&
  zeros (add v.c31 (opp w.c31)) &&
  zeros (add v.c32 (opp w.c32)) &&
  zeros (add v.c33 (opp w.c33)) &&
  zeros (add v.c34 (opp w.c34)) &&
  zeros (add v.c35 (opp w.c35)) &&
  zeros (add v.c36 (opp w.c36)) &&
  zeros (add v.c37 (opp w.c37)) &&
  zeros (add v.c38 (opp w.c38)) &&
  zeros (add v.c39 (opp w.c39)) &&
  zeros (add v.c40 (opp w.c40)) &&
  zeros (add v.c41 (opp w.c41)) &&
  zeros (add v.c42 (opp w.c42)) &&
  zeros (add v.c43 (opp w.c43)) &&
  zeros (add v.c44 (opp w.c44))
theorem act_same {v w : Vec} (h : same v w = true) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v x f n = act w x f n := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩, h35⟩, h36⟩, h37⟩, h38⟩, h39⟩, h40⟩, h41⟩, h42⟩, h43⟩, h44⟩ := h
  simp only [act, checked h0 x, checked h1 x, checked h2 x, checked h3 x, checked h4 x, checked h5 x, checked h6 x, checked h7 x, checked h8 x, checked h9 x, checked h10 x, checked h11 x, checked h12 x, checked h13 x, checked h14 x, checked h15 x, checked h16 x, checked h17 x, checked h18 x, checked h19 x, checked h20 x, checked h21 x, checked h22 x, checked h23 x, checked h24 x, checked h25 x, checked h26 x, checked h27 x, checked h28 x, checked h29 x, checked h30 x, checked h31 x, checked h32 x, checked h33 x, checked h34 x, checked h35 x, checked h36 x, checked h37 x, checked h38 x, checked h39 x, checked h40 x, checked h41 x, checked h42 x, checked h43 x, checked h44 x]
end
end Ladder
