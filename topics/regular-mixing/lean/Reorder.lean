import Normalize
import Mixed
import Alternation
import Optimization

noncomputable section
namespace Mixing
open Finset

variable {D : System}

lemma simple_wins {f : Score} (h : Wins f SimpleWord) : Wins f Mechanical := by
  obtain ⟨w, g, hw, hh⟩ := h
  exact ⟨w, g, simple_mechanical hw, hh⟩

lemma first_nonpos (hd : ∀ c, (D c).good) (ha : slope (D true) ≤ 0) :
    Wins (scores D 0) SimpleWord := by
  obtain ⟨A, B, l, h⟩ := normalize hd
  have hu : |slope (D true)| < 1 := (hd true).2.2.2.2
  have hv : |slope (D false)| < 1 := (hd false).2.2.2.2
  apply h
  rcases le_total l 0 with hl|hl
  · exact nonpos_wins hu hv hl
  rcases le_total (slope (D false)) 0 with hb|hb
  · exact negative_wins hu ha hv hb hl
  · exact mixed_wins hu ha hv hb hl

lemma second_nonpos (hd : ∀ c, (D c).good) (hb : slope (D false) ≤ 0) :
    Wins (scores D 0) Mechanical := by
  obtain ⟨w, g, hw, h⟩ := first_nonpos (D := fun c => D (!c)) (fun c => hd (!c)) hb
  obtain ⟨c, hc⟩ := simple_other hw
  refine ⟨prefixLetter c (flip w), g, hc, fun ε hε => ?_⟩
  obtain ⟨B, he⟩ := h ε hε
  let E := sensitivity D * |0-(D c).act 0|
  let C := max B (B+E+g-ε-(D c).pay 0)
  refine ⟨max 0 C, fun n => ?_⟩
  have hC := le_max_right (0:ℝ) C
  have hB : B ≤ max 0 C := (le_max_left _ _).trans hC
  constructor
  · cases n with
    | zero => simp [scores, total]
    | succ n =>
      have h0 := (he n).1
      unfold scores at h0 ⊢
      rw [interchange] at h0
      rw [prefix_total, Nat.cast_succ]
      have h1 := (abs_le.mp (cost_distance hd (flip w) n 0 ((D c).act 0))).2
      have h2 : B+E+g-ε-(D c).pay 0 ≤ max 0 C := (le_max_right _ _).trans hC
      unfold E at h2
      linarith
  · intro v
    have he' := (he n).2 (flip v)
    unfold scores at he' ⊢
    have hv : flip (flip v) = v := by funext i; simp [flip]
    rw [interchange, hv] at he'
    linarith

lemma base_wins (hd : ∀ c, (D c).good) : Wins (scores D 0) Mechanical := by
  rcases le_total (slope (D true)) 0 with ha|ha
  · exact simple_wins (first_nonpos hd ha)
  rcases le_total (slope (D false)) 0 with hb|hb
  · exact second_nonpos hd hb
  obtain ⟨A, B, l, h⟩ := normalize hd
  have hu : |slope (D true)| < 1 := (hd true).2.2.2.2
  have hv : |slope (D false)| < 1 := (hd false).2.2.2.2
  rcases le_or_gt l 0 with hl|hl
  · exact simple_wins (h _ (nonpos_wins hu hv hl))
  · exact h _ (increasing_wins ha (abs_lt.mp hu).2 hb (abs_lt.mp hv).2 hl)

end Mixing
end
