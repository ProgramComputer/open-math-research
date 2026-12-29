import Block

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}


def rebate (s : Finset ℕ) (c l : ℕ → ℝ) (a v : ℝ) :=
  mass s (fun i j => w c i j * max 0 (a + L l i j - v))

def rowBill (s : Finset ℕ) (c : ℕ → ℝ) (x : ℕ) :=
  c x * D c (insert x s) + W c (insert x s)

def Fills (s : Finset ℕ) (c l : ℕ → ℝ) (x : ℕ) (v : ℝ) :=
  rebate s c l (c x) v = c x * (v * D c (insert x s) - rowBill s c x)

def takeW (c : ℕ → ℝ) (b : Finset (ℕ × ℕ)) (i j : ℕ) :=
  if (i,j) ∈ b then w c i j else 0

theorem take_nonneg (hp : Pos s c) (b : Finset (ℕ × ℕ)) : 0 ≤ mass s (takeW c b) := by
  have h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ takeW c b i j := by
    intro i hi j hj
    unfold takeW
    split
    · exact mul_nonneg (hp _ hi).le (hp _ hj).le
    exact le_rfl
  exact div_nonneg (add_nonneg (sum_nonneg fun i hi => sum_nonneg (h i hi))
    (sum_nonneg fun i hi => h i hi i hi)) (by norm_num : (0:ℝ) ≤ 2)

/-- Find the new level by maximizing the average over the new row
together with an arbitrary subset of old placements. -/
theorem filling (hp : Pos s c) (ha : 0 < c x) (l : ℕ → ℝ) : ∃ v : ℝ, Fills s c l x v := by
  let T := D c (insert x s)
  have ht : 0 < T := by
    apply pos_sum _ (insert_nonempty x s)
    intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact ha
    exact hp i e
  let z := fun i j => c x + L l i j
  let U := (s ×ˢ s).powerset
  let num := fun b => c x * rowBill s c x + mass s (fun i j => takeW c b i j * z i j)
  let den := fun b => c x * T + mass s (takeW c b)
  have dp : ∀ b, 0 < den b := fun b => add_pos_of_pos_of_nonneg (mul_pos ha ht) (take_nonneg hp b)
  obtain ⟨b,_,hb⟩ := exists_max_image U (fun t => num t / den t)
    (show U.Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  let v := num b / den b
  let p := fun t i j => takeW c t i j * (z i j - v)
  have eq : ∀ t, mass s (p t) - c x * (v*T - rowBill s c x) = num t - v*den t := by
    intro t
    have h : mass s (p t) + mass s (takeW c t) * v =
        mass s (fun i j => takeW c t i j * z i j) := by
      rw [← mass_scale,← mass_add]
      exact mass_eq fun i _ j _ => by unfold p; ring
    unfold num den
    linarith only [h]
  refine ⟨v,le_antisymm ?_ ?_⟩
  · let t := (s ×ˢ s).filter fun ij => v < z ij.1 ij.2
    have ht' : t ∈ U := mem_powerset.mpr (filter_subset _ _)
    have h : rebate s c l (c x) v = mass s (p t) := by
      refine mass_eq fun i hi j hj => ?_
      change w c i j * max 0 (z i j - v) = _
      by_cases a : v < z i j
      · simp [p,t,takeW,hi,hj,a,max_eq_right (sub_nonneg.mpr a.le)]
      simp [p,t,takeW,hi,hj,a,max_eq_left (sub_nonpos.mpr (le_of_not_gt a))]
    rw [h]
    have e : num t ≤ v * den t := (div_le_iff₀ (dp t)).mp (hb t ht')
    change mass s (p t) ≤ c x * (v*T - rowBill s c x)
    linarith only [e,eq t]
  · have e : v * den b = num b := div_mul_cancel₀ _ (dp b).ne'
    have q : c x * (v*T - rowBill s c x) = mass s (p b) := by linarith only [eq b,e]
    change c x * (v*T - rowBill s c x) ≤ _
    rw [q]
    refine mass_mono fun i hi j hj => ?_
    have h : 0 ≤ w c i j := mul_nonneg (hp _ hi).le (hp _ hj).le
    unfold p takeW
    split
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) h
    rw [zero_mul]
    exact mul_nonneg h (le_max_left ..)

variable {v m : ℝ}

theorem top_paid (hp : Pos s c) (t : Top s u l m) (hf : Fills s c l x v) :
    (c x + m - v) * (W c s - W c u) ≤
      c x * (v * D c (insert x s) - (c x * D c (insert x s) + W c (insert x s))) := by
  change _ ≤ c x * (v * D c (insert x s) - rowBill s c x)
  rw [← hf,← mass_w,← mass_w,← mass_outside t.sub,mul_comm,← mass_scale]
  refine mass_mono fun i hi j hj => ?_
  have h : 0 ≤ w c i j := mul_nonneg (hp _ hi).le (hp _ hj).le
  unfold outside
  split
  · rw [zero_mul]
    exact mul_nonneg h (le_max_left ..)
  next e =>
    rw [t.level i hi j hj e]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) h

end PairSearch
end
