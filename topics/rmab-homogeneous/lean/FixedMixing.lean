import FixedModel

/-!
The two fair laws on A,B and G,H separate the four-step calculation
from the size of the population. The lower bound uses just the mass
at D. The passive comparison arm can start at D, so this bound is sharp.
-/

noncomputable section
namespace FixedArm
open State

private theorem mixAtom (x : State) (f : State → ℝ) :
    sum6 (fun y => (if x = y then (1 : ℝ) else 0) * f y) = f x := by
  cases x <;> simp [sum6]

private theorem mixKernel (s : State) (a : Bool) (f : State → ℝ) :
    sum6 (fun y => kernel s a y * f y) =
      (f (next s a false) + f (next s a true)) / 2 := by
  conv_rhs =>
    rw [← mixAtom (next s a false) f, ← mixAtom (next s a true) f]
  simp only [sum6, kernel]
  ring

/-- Each word is evaluated by multiplying its first transition matrix
by the transition probabilities of the remaining word. -/
theorem law_step (a : Bool) (w : List Bool) (s t : State) :
    law (a :: w) s t = sum6 (fun y => kernel s a y * law w y t) := by
  rw [mixKernel]
  rfl

theorem valid_ok : Valid := by
  intro s a
  refine ⟨?_, ?_, ?_⟩
  · cases s <;> cases a <;> norm_num [reward]
  · intro t
    unfold kernel
    split <;> split <;> norm_num
  · simpa using mixKernel s a (fun _ => 1)

private theorem mixNonneg (w : List Bool) (s t : State) : 0 ≤ law w s t := by
  induction w generalizing s with
  | nil => simp only [law]; split <;> norm_num
  | cons a w ih =>
    rw [law]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

private theorem mixD (w : List Bool) (t : State) :
    law w D t = if D = t then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [law, next, ih] <;> ring

/-- Probability of D after applying a suffix to the uniform law on A,B. -/
private def mixRisk (w : List Bool) := (law w B D + law w A D) / 2

/-- Probability of D after applying a suffix to the uniform law on G,H. -/
private def mixSafe (w : List Bool) := (law w H D + law w G D) / 2

private theorem mixRisk_bound (a : Bool) (w : List Bool) :
    1/2 ≤ mixRisk (a :: w) := by
  have ha := mixNonneg w A D
  have hb := mixNonneg w B D
  have hd : law w D D = 1 := by simp [mixD]
  cases a <;> simp [mixRisk, law, next] <;> linarith

private theorem mixSafe_bound (a b : Bool) (w : List Bool) :
    1/4 ≤ mixSafe (a :: b :: w) := by
  have step (v : List Bool) :
      mixSafe (a :: v) = (law v W D + mixRisk v) / 2 := by
    cases a <;> simp [mixSafe, mixRisk, law, next]
    ring
  rw [step]
  linarith [mixRisk_bound b w, mixNonneg (b :: w) W D]

private theorem mixWait_bound (a b c : Bool) : 1/4 ≤ law [a,b,c] W D := by
  cases a
  · exact mixSafe_bound b c []
  · change 1/4 ≤ mixRisk [b,c]
    linarith [mixRisk_bound b [c]]

private theorem mixFirst (w : List Bool) (hu : 1/2 ≤ mixRisk w)
    (hj : 1/4 ≤ mixSafe w) (hw : 1/4 ≤ law w W D)
    (s : State) (a : Bool) : 1/4 ≤ law (a :: w) s D := by
  have hd : law w D D = 1 := by simp [mixD]
  unfold mixRisk at hu
  unfold mixSafe at hj
  cases s <;> cases a <;> simp [law, next] <;> linarith

private theorem mixOverlap (w : List Bool) (s t : State)
    (hs : 1/4 ≤ law w s D) (ht : 1/4 ≤ law [false,false,false,false] t D) :
    1/4 ≤ overlap s t w := by
  have hn (i : State) : 0 ≤ min (law w s i) (law [false,false,false,false] t i) :=
    le_min (mixNonneg _ _ _) (mixNonneg _ _ _)
  unfold overlap sum6
  linarith [hn A, hn B, hn W, hn G, hn H, le_min hs ht]

theorem mixing_ok : Mixing := by
  have massD (s : State) (a b c d : Bool) : 1/4 ≤ law [a,b,c,d] s D :=
    mixFirst [b,c,d] (mixRisk_bound b [c,d]) (mixSafe_bound b c [d])
      (mixWait_bound b c d) s a
  constructor
  · intro s t a b c d
    exact mixOverlap _ _ _ (massD s a b c d) (massD t false false false false)
  · refine ⟨G, D, true, false, false, false, ?_⟩
    have below (i : State) (h : D ≠ i) :
        min (law [true,false,false,false] G i) (law [false,false,false,false] D i) = 0 := by
      rw [mixD, ite_eq_right h, min_eq_right (mixNonneg _ _ _)]
    have exactD : law [true,false,false,false] G D = 1/4 := by
      norm_num [law, next]
    simp only [overlap, sum6]
    rw [below A (by decide), below B (by decide), below W (by decide),
      below G (by decide), below H (by decide), exactD, mixD]
    norm_num

end FixedArm
