import Expectation

/-! Clear a positive common denominator at each of the seven coordinates.
The resulting price uses only addition and multiplication of natural numbers. -/
noncomputable section
namespace Channels
structure Fr where
  n : ℕ
  d : ℕ

namespace Fr
def good (x : Fr) := x.n ≤ x.d ∧ 0 < x.d
def prob (x : Fr) : ℝ := x.n / (x.d : ℝ)
def blend (x : Fr) (f : Bool → ℕ) := (x.d - x.n) * f false + x.n * f true

theorem blend_eq {x : Fr} (hx : x.good) {y : ℕ}
    {f : Bool → ℕ} {F : Bool → ℝ} (h : ∀ i, (f i : ℝ) = ↑y * F i) :
    ((x.blend f : ℕ) : ℝ) = ↑(x.d * y) * mix x.prob F := by
  have hd : (0 : ℝ) < x.d := by exact_mod_cast hx.2
  unfold blend mix prob
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx.1, h, h]
  field_simp
end Fr

def integer (v : Table) (a b c d e f g : Fr) :=
  a.blend fun i => b.blend fun j => c.blend fun k => d.blend fun l =>
    e.blend fun m => f.blend fun n => g.blend fun o => v i j k l m n o

def den (a b c d e f g : Fr) :=
  a.d * (b.d * (c.d * (d.d * (e.d * (f.d * (g.d * 1))))))

theorem integer_eq (v : Table) {a b c d e f g : Fr}
    (ha : a.good) (hb : b.good) (hc : c.good) (hd : d.good)
    (he : e.good) (hf : f.good) (hg : g.good) :
    (integer v a b c d e f g : ℝ) = ↑(den a b c d e f g) *
      val v ⟨a.prob,b.prob,c.prob,d.prob,e.prob,f.prob,g.prob⟩ := by
  unfold integer den val
  apply Fr.blend_eq ha
  intro i
  apply Fr.blend_eq hb
  intro j
  apply Fr.blend_eq hc
  intro k
  apply Fr.blend_eq hd
  intro l
  apply Fr.blend_eq he
  intro m
  apply Fr.blend_eq hf
  intro n
  apply Fr.blend_eq hg
  intro o
  simp only [Nat.cast_one, one_mul]

def trans (i : Bool) : Fr := ⟨if i then 1 else 999,1000⟩

theorem trans_good (i : Bool) : (trans i).good := by
  unfold Fr.good; cases i <;> decide

theorem trans_eq (i : Bool) : (trans i).prob = T (bit i) := by
  cases i <;> norm_num [trans, Fr.prob, bit, T, q, p]

def D : ℕ := 1000^7

def moved (v : Table) (a b c d e f g : Bool) :=
  integer v (trans a) (trans b) (trans c) (trans d) (trans e) (trans f) (trans g)

theorem moved_eq (v : Table) (a b c d e f g : Bool) :
    (moved v a b c d e f g : ℝ) = ↑D *
      val v ⟨T (bit a),T (bit b),T (bit c),T (bit d),T (bit e),T (bit f),T (bit g)⟩ := by
  have h := integer_eq v (trans_good a) (trans_good b) (trans_good c)
    (trans_good d) (trans_good e) (trans_good f) (trans_good g)
  simp only [trans_eq] at h
  have he : den (trans a) (trans b) (trans c) (trans d) (trans e) (trans f) (trans g) = D := by
    change (1000 : ℕ) * (1000 * (1000 * (1000 * (1000 * (1000 * (1000 * 1)))))) = D
    decide +kernel
  rw [he] at h
  exact h

def off (v : Table) (G : ℕ) (b c d e f g : Bool) : Prop :=
  D * (G + v false b c d e f g) = moved v false g f e d c b

def onState (v : Table) (C G : ℕ) (b c d e f g : Bool) : Prop :=
  4 * D * (G + v true b c d e f g) = 3 * D * C +
    moved v true g f e d c b + 3 * moved v g f e d c b true

theorem at_corners (v : Table) (C G : ℕ)
    (hoff : ∀ b c d e f g, off v G b c d e f g)
    (hon : ∀ b c d e f g, onState v C G b c d e f g)
    (a b c d e f g : Bool) :
    defect v C G (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) (bit g) = 0 := by
  have Dpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by decide)
  have t0 : T (bit false) = q := by simp [T, bit]
  have t1 : T (bit true) = 1-p := by simp [T, bit]
  unfold defect
  rw [price_bit]
  apply mul_left_cancel₀ Dpos.ne'
  rw [mul_zero]
  cases a
  · have h := congrArg (Nat.cast : ℕ → ℝ) (show D * (G + v false b c d e f g) =
        moved v false g f e d c b from hoff b c d e f g)
    rw [Nat.cast_mul, Nat.cast_add, moved_eq, t0] at h
    rw [show bit false = 0 by rfl]
    linarith only [h]
  · have h := congrArg (Nat.cast : ℕ → ℝ) (show 4 * D * (G + v true b c d e f g) =
        3 * D * C + moved v true g f e d c b + 3 * moved v g f e d c b true
        from hon b c d e f g)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,moved_eq,t1] at h
    rw [show bit true = 1 by rfl]
    unfold μ
    linarith only [h]

end Channels
end
