import LSupport

/-! Two choices of the price parameter give the same limiting population. -/
noncomputable section
namespace Sens
set_option maxHeartbeats 1500000

def Choice (f : ℝ) : Prop := f = 9/100 ∨ f = 17/200
def Small (s : ℝ) : Prop := |s| ≤ 1/100
def volt (s : ℝ) := 9+4*s
def leaf (s : ℝ) := 9-32*s-16*s^2
def price (f s : ℝ) := 6/5*(1-s)*(1+f*s)
def count (f s : ℝ) := leaf s * price f s ^ 2
def loads (s : ℝ) : Four := ⟨9/2+8*s^2,20,leaf s,leaf (-s)⟩
def people (f s : ℝ) : Four := ⟨9/2+8*s^2,20,count f s,count f (-s)⟩
def rates (f s : ℝ) : Four :=
  ⟨6/5*(4*f)*(1-s^2),6/5*((4+f)/5)*(1-s^2),price f s,price f (-s)⟩

theorem Small.neg {s : ℝ} (h : Small s) : Small (-s) := by
  unfold Small; rw [abs_neg]; exact h

theorem Small.sq {s : ℝ} (h : Small s) : s^2 ≤ 1/10000 := by
  have g := pow_le_pow_left₀ (abs_nonneg s) h 2
  rw [sq_abs] at g
  linarith

theorem bounds {f s : ℝ} (hf : Choice f) (hs : Small s) :
    (64 ≤ volt s^2 ∧ volt s^2 ≤ 324) ∧ (0 < leaf s ∧ leaf s < 10) ∧
    (1 ≤ price f s ∧ price f s ≤ 2) := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  have c := hs.sq
  have d := sq_nonneg s
  unfold volt leaf price
  rcases hf with rfl|rfl <;> exact ⟨⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem leaf_bounds {f s : ℝ} (hf : Choice f) (hs : Small s) :
    (0 < count f s ∧ count f s < 100) ∧
    (0 ≤ leaf s ∧ leaf s ≤ count f s ∧ leaf s ≤ 100) := by
  obtain ⟨_,⟨a,b⟩,c,d⟩ := bounds hf hs
  have h : (0:ℝ) < price f s := by linarith
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one c 2) a.le
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le d 2) a.le
  unfold count
  exact ⟨⟨mul_pos a (pow_pos h _),by linarith⟩,a.le,by linarith,by linarith⟩

theorem identities (s : ℝ) :
    Balance (loads s) (matrix (volt s) (volt (-s))) ∧
    RankOne (matrix (volt s) (volt (-s))) := by
  simp only [Balance, RankOne, matrix, loads, loss, leaf, volt]
  constructor <;> exact ⟨by ring,by ring,by ring,by ring⟩

theorem feasible {f s : ℝ} (hf : Choice f) (hs : Small s) :
    Population (people f s) ∧
    Feasible (people f s) (loads s) (matrix (volt s) (volt (-s))) := by
  obtain ⟨c,g⟩ := leaf_bounds hf hs
  obtain ⟨d,h⟩ := leaf_bounds hf hs.neg
  obtain ⟨hb,e1,e2,e3,e4⟩ := identities s
  have r : 0 < 9/2+8*s^2 := by linarith [sq_nonneg s]
  have m : 9/2+8*s^2 < 100 := by linarith [hs.sq]
  refine ⟨⟨⟨r,m⟩,⟨?_,?_⟩,c,d⟩,⟨r.le,le_rfl,m.le⟩,⟨?_,le_rfl,?_⟩,
    g,h,⟨le_rfl,?_⟩,⟨le_rfl,?_⟩,(bounds hf hs).1,(bounds hf hs.neg).1,hb,
    e1.le,e2.le,e3.le,e4.le⟩ <;> norm_num [people,loads,matrix]

theorem prices {f s : ℝ} (hf : Choice f) (hs : Small s) :
    (rates f s).a ≤ 1 ∧ (rates f s).b ≤ 1 ∧ Dual (rates f s) (volt s) (volt (-s)) := by
  have h := hs.sq
  have p := sq_nonneg s
  obtain ⟨a,b⟩ := abs_le.mp hs
  simp only [Dual, rates, price, volt]
  rcases hf with rfl|rfl <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    first | ring1 | linarith

theorem family {f s : ℝ} (hf : Choice f) (hs : Small s) :
    Optimal EV.utility (people f s) (loads s) (matrix (volt s) (volt (-s))) := by
  obtain ⟨a,b,g⟩ := prices hf hs
  obtain ⟨hp,h⟩ := feasible hf hs
  obtain ⟨hc,hr⟩ := identities s
  have hc1 := bounds hf hs
  have hc2 := bounds hf hs.neg
  refine optimal_of_support (k := rates f s) h hr (at_cap hp.1.1 a)
    (at_cap hp.2.1.1 b) ?_ ?_ (support g hc)
  · exact at_price (lt_of_lt_of_le zero_lt_one hc1.2.2.1) hc1.2.1.1 rfl
  · exact at_price (lt_of_lt_of_le zero_lt_one hc2.2.2.1) hc2.2.1.1 rfl

end Sens
