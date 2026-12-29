import Users
import SlackDefs

/-! One resource at a time. An exclusive user contributes a positive
or negative expected power. Common users change both loads but have
zero cost difference. -/
noncomputable section
namespace Congestion
open Finset
set_option maxHeartbeats 800000

variable {I E : Type} [Fintype I] [DecidableEq I]

def charge (j : ℕ) (m v : ℝ) := m^j + if j = 2 then v else 0

def effect (X Y Z j : ℕ) (t : ℝ) :=
  (1-t)*«first» X Y Z j + t*lastDiff X Y Z j - t*(1-t)*curve X Y Z j

def exposed (X Y Z j : ℕ) (t d : ℝ) :=
  charge j (1 + (t*X + (1-t)*Y) - d)
    (t * (1-t) * ((X : ℝ) + Y - 2 * Z) - t*(1-t))

lemma charge_avg (f : I → Bool → ℝ) (s : Finset I) (t : ℝ) (j : ℕ) (hj : j ≤ 2) :
    avg t (fun b => readSum f s b ^ j) = charge j (mu t f s) (variance t f s) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [charge,avg_const]
  · simpa [charge] using mean_value t f s
  · simpa [charge] using second_value t f s

lemma player_charge (a b : I → Bool) (j : ℕ) (hj : j ≤ 2) (t : ℝ) (i : I) :
    (bit (a i) - bit (b i)) *
      avg t (fun s => readSum (user a b) (univ.erase i) s ^ j) =
    (bit (a i) - bit (both a b i)) * exposed (count a) (count b) (count (both a b)) j t t -
    (bit (b i) - bit (both a b i)) * exposed (count a) (count b) (count (both a b)) j t (1-t) := by
  rw [charge_avg _ _ _ _ hj,mu_erase,var_erase]
  unfold exposed oneAvg user both
  cases a i <;> cases b i <;> simp [bit]

lemma two_sides (X Y Z j : ℕ) (t : ℝ) (hj : j ≤ 2) :
    ((X : ℝ) - Z)*exposed X Y Z j t t -
      ((Y : ℝ) - Z)*exposed X Y Z j t (1-t) = effect X Y Z j t := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [exposed,charge,effect,«first»,lastDiff,curve] <;> ring

lemma resource_test (a b : I → Bool) (j : ℕ) (hj : j ≤ 2) (t : ℝ) :
    ∑ i, (bit (a i) - bit (b i)) *
      avg t (fun s => readSum (user a b) (univ.erase i) s ^ j) =
    effect (count a) (count b) (count (both a b)) j t := by
  simp only [player_charge a b j hj,Finset.sum_sub_distrib,← Finset.sum_mul,bitsum]
  exact two_sides _ _ _ _ t hj

def diff (g : Game I E) [Fintype E] (D O : Profile I E) (i : I) (s : I → Bool) :=
  cost g i (D i) (mix D O s) - cost g i (O i) (mix D O s)

variable [Fintype E]

lemma test_nonpos (g : Game I E) (D O : Profile I E) (h : Dominant g D) (l : Legal g O)
    (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    avg t (fun s => ∑ i, diff g D O i s) ≤ 0 := by
  apply avg_nonpos _ h₀ h₁
  intro s
  apply sum_nonpos
  intro i _
  have hs : Legal g (mix D O s) := by
    intro k
    unfold mix
    split
    · exact h.1 k
    · exact l k
  exact sub_nonpos.mpr (h.2 i _ hs _ (l i))

end Congestion
