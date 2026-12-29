import ChannelClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Channels
open Classical

variable {x : State}
def pair (x : State) := ranked (failure x)

def age : ℕ → ℝ
  | 0 => 1
  | n+1 => T (age n)

def beta : State := ⟨age 2, age 4, age 6, age 8, age 10, age 12, 1-p⟩

def rival : Rule := fun x => if x = beta then true else false

theorem rival_step (x : State) : success rival x = if ranked x = beta then swap beta else ranked x := by
  by_cases he : ranked x = beta <;> simp [success, rival, he]

theorem age_one : age 1 = 1-p := by simp [age, T]

theorem forced (x : State) :
    ranked (pair (pair (pair (pair (pair (pair (pair x))))))) = beta := by
  simp only [beta, show age 2 = T (age 1) from rfl, show age 4 = T (T (age 2)) from rfl,
    show age 6 = T (T (age 4)) from rfl, show age 8 = T (T (age 6)) from rfl,
    show age 10 = T (T (age 8)) from rfl, show age 12 = T (T (age 10)) from rfl, age_one]
  rfl

theorem Legal.lo (h : Legal x) : 3/4000 ≤ chance x := by
  have hl := h.1.1
  unfold p at hl
  unfold chance μ
  linarith

theorem Legal.hi (h : Legal x) : chance x ≤ 3/4 := by
  have hl := h.1.2
  unfold q at hl
  unfold chance μ
  linarith

theorem Legal.prob (h : Legal x) : 0 < chance x ∧ chance x < 1 :=
  ⟨by linarith [h.lo],by linarith [h.hi]⟩

theorem Prob.bounds {a : ℝ} (h : Prob a) : 0 ≤ a ∧ a ≤ 1 := by
  unfold Prob p q at h
  constructor <;> linarith

theorem T_prob {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : Prob (T a) := by
  unfold Prob T p q
  constructor <;> linarith

theorem Prob.step {a : ℝ} (h : Prob a) : Prob (T a) := T_prob h.bounds

theorem T_reverse {a b : ℝ} (h : b ≤ a) : T a ≤ T b := by
  unfold T p q
  linarith

theorem Legal.fail (h : Legal x) : Legal (failure x) := by
  have hh : Prob (T ((1-μ)*x.a / (1-chance x))) := by
    apply T_prob
    have hq := sub_pos.mpr h.prob.2
    have ha := h.1.bounds
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num [μ]) ha.1) hq.le
    · rw [div_le_one hq, chance]
      linarith [ha.2]
  rcases h with ⟨_,b,c,d,e,f,g,bc,cd,de,ef,fg⟩
  exact ⟨hh,g.step,f.step,e.step,d.step,c.step,b.step,
    T_reverse fg,T_reverse ef,T_reverse de,T_reverse cd,T_reverse bc⟩

theorem reset_prob : Prob (1-p) := by norm_num [Prob,p,q]

theorem Legal.rank (h : Legal x) : Legal (ranked x) := by
  rcases h with ⟨_,b,c,d,e,f,g,bc,cd,de,ef,_⟩
  exact ⟨g.step,f.step,e.step,d.step,c.step,b.step,reset_prob,
    T_reverse ef,T_reverse de,T_reverse cd,T_reverse bc,b.step.1⟩

theorem Legal.first (h : Legal x) : First (ranked x) := by
  rcases h with ⟨_,_,_,_,_,_,g,bc,cd,de,ef,fg⟩
  exact ⟨T_reverse fg, T_reverse (fg.trans ef),
    T_reverse ((fg.trans ef).trans de), T_reverse (((fg.trans ef).trans de).trans cd),
    T_reverse ((((fg.trans ef).trans de).trans cd).trans bc),g.step.1⟩

theorem Legal.reorder (h : Legal x) (t : First x) : Legal (swap x) := by
  rcases h with ⟨a,b,c,d,e,f,g,_,cd,de,ef,fg⟩
  exact ⟨b,a,c,d,e,f,g,t.2.1,cd,de,ef,fg⟩

theorem Legal.next (h : Legal x) (π : Rule) : Legal (success π x) := by
  unfold success
  split
  · exact h.rank.reorder h.first
  · exact h.rank

theorem start : Legal initial := by norm_num [initial,Legal,Prob,p,q]

theorem start_first : First initial := by norm_num [initial,First]

theorem Legal.fs (h : Legal x) : Legal (pair x) := h.fail.rank

theorem beta_legal : Legal beta := by
  rw [← forced initial]
  exact start.fs.fs.fs.fs.fs.fs.fs.rank

theorem swap_legal : Legal (swap beta) := by
  rw [← forced initial]
  have h := start.fs.fs.fs.fs.fs.fs.fs
  exact h.rank.reorder h.first

end Channels
end
