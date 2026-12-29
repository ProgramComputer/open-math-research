import Budget

namespace Booking

lemma accumulated {F : Offers} {a : State} {r : ℕ} (run : Run F a r)
    {L : ℕ} (lim : a.jobs.card ≤ 2^L) : r ≤ reserve F a L L := by
  induction run with
  | empty _ => exact Nat.zero_le _
  | @next a b r before step ok ih =>
    obtain ⟨sh,cap,more,long⟩ := billing before.feasible step ok lim
    have bound := afford sh more long L
    rw [min_eq_left cap] at bound
    exact (Nat.add_le_add_right (ih ((Finset.card_le_card sh.1).trans lim)) _).trans bound

theorem resolution : Claim := by
  intro F a r run L lim
  exact (accumulated run lim).trans (reserve_le run.feasible L L)

#print axioms Booking.resolution
end Booking
