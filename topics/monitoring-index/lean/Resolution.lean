import Prices

namespace Monitor

lemma fixed_action {p : ℝ} {a : Bool} (h : Forces p a) {π : Policy} (opt : Best p π) :
    π focus = a := by
  obtain ⟨f,reg,d,upper,force⟩ := h
  exact force π A av (opt f reg d upper A av)

theorem resolution : Claim := by
  have good : Valid focus := advance_ok (advance_ok cv)
  refine ⟨rows.1,rows.2.1,rows.2.2,concavity,fun _ h => (bounds h).1,
    good,lowForces,highForces,?_⟩
  rintro ⟨f,best,grows⟩
  have lo := fixed_action lowForces (best _ (by norm_num : (0 : ℝ) < 43/200))
  have hi := fixed_action highForces (best _ (by norm_num : (0 : ℝ) < 47/200))
  have i := grows (43/200) (47/200) (by norm_num) (by norm_num) focus good lo
  rw [hi] at i
  contradiction

#print axioms Monitor.resolution
end Monitor
