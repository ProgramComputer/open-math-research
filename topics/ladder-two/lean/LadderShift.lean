import LadderPoly
open Polynomial
namespace Ladder
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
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
def minor (f : ℕ → ℝ) (n i j : ℕ) := f (n+i+1)*f (n+j) - f (n+i)*f (n+j+1)
def act (v : Vec) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
    ev x v.c0 * minor f n 0 1 +
    ev x v.c1 * minor f n 0 2 +
    ev x v.c2 * minor f n 0 3 +
    ev x v.c3 * minor f n 0 4 +
    ev x v.c4 * minor f n 0 5 +
    ev x v.c5 * minor f n 1 2 +
    ev x v.c6 * minor f n 1 3 +
    ev x v.c7 * minor f n 1 4 +
    ev x v.c8 * minor f n 1 5 +
    ev x v.c9 * minor f n 2 3 +
    ev x v.c10 * minor f n 2 4 +
    ev x v.c11 * minor f n 2 5 +
    ev x v.c12 * minor f n 3 4 +
    ev x v.c13 * minor f n 3 5 +
    ev x v.c14 * minor f n 4 5
def step (v : Vec) : Vec := ⟨
  (mul [0,0,0,0,1] v.c4),
  (mul [0,0,0,0,1] v.c8),
  (mul [0,0,0,0,1] v.c11),
  (mul [0,0,0,0,1] v.c13),
  (mul [0,0,0,0,1] v.c14),
  (add v.c0 (add (mul [0,0,1,-1] v.c4) (mul [0,0,0,-1,-1] v.c8))),
  (add v.c1 (add (mul [0,-1,7,1] v.c4) (mul [0,0,0,-1,-1] v.c11))),
  (add v.c2 (add (mul [0,-6] v.c4) (mul [0,0,0,-1,-1] v.c13))),
  (add v.c3 (add (mul [1,-2] v.c4) (mul [0,0,0,-1,-1] v.c14))),
  (add v.c5 (add (mul [0,-1,7,1] v.c8) (mul [0,0,-1,1] v.c11))),
  (add v.c6 (add (mul [0,-6] v.c8) (mul [0,0,-1,1] v.c13))),
  (add v.c7 (add (mul [1,-2] v.c8) (mul [0,0,-1,1] v.c14))),
  (add v.c9 (add (mul [0,-6] v.c11) (mul [0,1,-7,-1] v.c13))),
  (add v.c10 (add (mul [1,-2] v.c11) (mul [0,1,-7,-1] v.c14))),
  (add v.c12 (add (mul [1,-2] v.c13) (mul [0,6] v.c14)))⟩
def Rec (x : ℝ) (f : ℕ → ℝ) : Prop := ∀ n : ℕ, f (n+6) =
  (1-2*x)*f (n+5) - 6*x*f (n+4) - x*(1-7*x-x^2)*f (n+3) +
  x^2*(1-x)*f (n+2) + x^3*(x+1)*f (n+1) - x^4*f n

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
  add v.c14 (mul p w.c14)⟩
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
  zeros (add v.c14 (opp w.c14))
theorem act_same {v w : Vec} (h : same v w = true) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v x f n = act w x f n := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  simp only [act, checked h0 x, checked h1 x, checked h2 x, checked h3 x, checked h4 x, checked h5 x, checked h6 x, checked h7 x, checked h8 x, checked h9 x, checked h10 x, checked h11 x, checked h12 x, checked h13 x, checked h14 x]
end
end Ladder
