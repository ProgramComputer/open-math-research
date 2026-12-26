import BVariantBounds
import BVariantTrace

/-!
# Counterexamples for the two alternative conventions

The six-slot run ends empty after the fifth slot because only a fraction
of the unused capacity can be replenished in each valley. In the three-slot
run a one-slot delay after spilling causes the second slot to drain the
full battery. In each example the final demand is the peak.
-/

noncomputable section
namespace Shaving
namespace Variant

private lemma six_cases {i : ℕ} (h : i < six.n) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  change i < 6 at h
  omega

private lemma six_comparator : Comparator six sixBuy sixLevel 2650 := by
  refine ⟨by norm_num [six], rfl, ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · norm_num [six, sixLevel]
    rcases six_cases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [six, sixLevel]
  · intro i hi
    rcases six_cases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [six, sixBuy, sixLevel]

private def grossLevels : ℕ → ℝ
  | 0 => 245
  | 1 => 145
  | 2 => 155
  | 3 => 55
  | 4 => 74
  | _ => 0

private def grossBuys : ℕ → ℝ
  | 1 => 105
  | 3 => 455
  | 5 => 2700
  | _ => 2600

private lemma gross_request (a : Rule) {i : ℕ} (hi : i < six.n) :
    request .gross six a false i (grossLevels i) 0 = grossBuys i := by
  by_cases h : i < 5
  · rw [request, six_target a h]
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    cases a <;> rcases casesI with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [six, sixTarget, sixAverage, grossLevels, grossBuys, floorAt]
  · change i < 6 at hi
    have e : i = 5 := by omega
    subst i
    exact empty_peak .gross six a (i := 5) (s := 0) (by decide) (by decide) rfl

private lemma gross_trace (a : Rule) : Trace .gross six a grossBuys grossLevels (fun _ => 0) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · norm_num [six, grossLevels]
    rcases six_cases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [six, grossLevels]
  · intro i hi
    refine ⟨?_, gross_request a hi, ?_⟩ <;>
      rcases six_cases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [six, grossBuys, grossLevels, debit]

private lemma three_cases {i : ℕ} (h : i < three.n) : i = 0 ∨ i = 1 ∨ i = 2 := by
  change i < 3 at h
  omega

private lemma three_comparator : Comparator three threeBuy threeLevel 7 := by
  refine ⟨by norm_num [three], rfl, ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · norm_num [three, threeLevel]
    rcases three_cases h with rfl|rfl|rfl <;> norm_num [three, threeLevel]
  · intro i hi
    rcases three_cases hi with rfl|rfl|rfl <;> norm_num [three, threeBuy, threeLevel]

private def strictLevels : ℕ → ℝ
  | 0 | 1 => 2
  | _ => 0

private def strictStarts : ℕ → ℕ
  | 0 | 1 => 0
  | _ => 1

private def strictBuys : ℕ → ℝ
  | 0 => 1
  | 1 => 6
  | _ => 8

private lemma strict_request {i : ℕ} (hi : i < three.n) :
    request .earlier three .sinceFull false i (strictLevels i) (strictStarts i) =
      strictBuys i := by
  rcases three_cases hi with rfl|rfl|rfl
  · rw [request, show strictStarts 0 = 0 from rfl, three_first]
    norm_num [three, strictLevels, strictBuys, floorAt]
  · rw [request, show strictStarts 1 = 0 from rfl, three_second]
    norm_num [three, strictLevels, strictBuys, floorAt]
  · exact empty_peak .earlier three .sinceFull (i := 2) (s := 1) (by decide) (by decide) rfl

private lemma strict_trace : Trace .earlier three .sinceFull strictBuys strictLevels strictStarts := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · norm_num [three, strictLevels]
    rcases three_cases h with rfl|rfl|rfl <;> norm_num [three, strictLevels]
  · intro i hi
    refine ⟨?_, strict_request hi, ?_⟩ <;>
      rcases three_cases hi with rfl|rfl|rfl <;>
      norm_num [three, strictBuys, strictStarts, strictLevels, debit]

end Variant

open Variant in
theorem alternative_failures : AlternativeFailures := by
  constructor
  · intro a
    exact failure_of_trace six_comparator (gross_trace a) (by decide) rfl
  · exact failure_of_trace three_comparator strict_trace (by decide) rfl

#print axioms alternative_failures

end Shaving
