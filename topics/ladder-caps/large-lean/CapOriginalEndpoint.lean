import CapEndpointGraph
import CapFreeSigned
import CapFreeThree
import CapFreeThird
import CapMarkedTwo
import CapMarkedHalf
import CapMarkedFour
import CapMarkedQuarter

noncomputable section

namespace CapRationalEndpoint

/-- In the large-cap length window, every split capped ladder row obeys the
rational endpoint upper bound at `-1`. -/
theorem capped_endpoint {s n : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s)
    (hreal : (Six.poly s n).Splits) :
    |(Six.poly s n).eval (-1)| ≤ (37/10 : ℝ)^n / 4 :=
  capped_endpoint_of_evaluations s n hn (by omega) hreal
    (capped_two hn hs) (capped_half hn hs)
    ((capped_eval_le_free s n (by norm_num)).trans (free_three (by omega)))
    ((capped_eval_le_free s n (by norm_num)).trans (free_third (by omega)))
    (capped_four hn hs) (capped_quarter hn hs)

theorem signed_difference_bound {s n : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s)
    (hreal : (Six.poly s n).Splits) :
    |(Six.poly s n).eval (-1) - (Free.poly n).eval (-1)| ≤ (37/10 : ℝ)^n / 2 := by
  calc
    _ ≤ |(Six.poly s n).eval (-1)| + |(Free.poly n).eval (-1)| := abs_sub _ _
    _ ≤ _ := by
      have hc := capped_endpoint hn hs hreal
      have hf := free_endpoint hn
      linarith

#print axioms capped_endpoint
#print axioms signed_difference_bound

end CapRationalEndpoint
