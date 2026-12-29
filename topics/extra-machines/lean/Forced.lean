import Overlap
import Delay

/-! If every fixed input had a small expected cost, the occupied event
would survive until more jobs run than there are machines. -/

noncomputable section
namespace Extra
variable {Ω : Type} {m n i : ℕ} {x : Input} {t : ℝ}
variable {A : Ω → Policy m n} {L : Law Ω} {cost : Input → ℝ}

theorem branchTime (hl : Threshold Ω A L cost) (avoid : ¬ Loss n cost)
    (h : Past i t x) (hn : 2 * size (i+1) ≤ n)
    (he : dur (size i) ≤ L.p (occupied A x i t)) :
    ∃ k < bins i, dur (size (i+1)) < L.p (hit A x i t k) :=
  richBin L i _ _ _ he
    (lt_of_not_ge fun hd => avoid (stopBad hl h hn hd)) (covered A h hn)

theorem uniformGap (hl : Threshold Ω A L cost) (count : n = 2 * size (m+1)) :
    Loss n cost := by
  by_contra avoid
  have cap (i : ℕ) (hi : i ≤ m) : 2 * size (i+1) ≤ n := by
    rw [count]
    exact Nat.mul_le_mul_left 2 (size_mono (Nat.succ_le_succ hi))
  have reach (i : ℕ) (hi : i ≤ m) :
      ∃ (x : Input) (t : ℝ), Past i t x ∧ dur (size i) ≤ L.p (occupied A x i t) := by
    induction i with
    | zero =>
      refine ⟨blank,0,beginPast,?_⟩
      have eq : occupied A blank 0 0 = Set.univ := by
        ext w
        exact ⟨fun _ => Set.mem_univ w,fun _ => ⟨∅,Finset.empty_subset _,rfl,
          fun _ hj => False.elim (Finset.notMem_empty _ hj)⟩⟩
      rw [eq,L.full]
      norm_num [dur,size]
    | succ i ih =>
      have a : i ≤ m := Nat.le_of_succ_le hi
      obtain ⟨y,r,h,he⟩ := ih a
      obtain ⟨k,hk,hp⟩ := branchTime hl avoid h (cap _ a) he
      obtain ⟨ht,hu⟩ := endBounds (t := r) hk
      have next := advance h ht.le hu (nextRoom h)
      refine ⟨_,_,next,hp.le.trans (L.mono ?_)⟩
      exact fun w hw => preserved h next ht (cap _ a) (cap _ hi) (retain h hk hw)
  obtain ⟨y,r,h,he⟩ := reach m le_rfl
  obtain ⟨k,hk,hp⟩ := branchTime hl avoid h (cap _ le_rfl) he
  have none : hit A y m r k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    exact Nat.not_succ_le_self _ (roomLeft h (cap _ le_rfl) (retain h hk hw))
  rw [none,L.empty] at hp
  exact hp.asymm (dur_pos (size_pos _))

end Extra
end
