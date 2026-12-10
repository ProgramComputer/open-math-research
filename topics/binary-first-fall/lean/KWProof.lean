import KWGraded
import KWEnd

namespace Semaev
variable {ι : Type*} [Fintype ι] {n d e : ℕ} {s g : Fin n → Bin ι}

omit [Fintype ι] in
theorem trivial_below (h : e < d) :
    TrivialAt d e s g ↔ ∀ i, Earlier e (g i) := by
  constructor
  · rintro ⟨A,B,hA,hB,hg⟩ i
    have z {p : Bin ι} (hp : CoeffAt d e p) : p = 0 :=
      hp.elim id fun hh => (Nat.not_le.mpr h hh.1).elim
    have za := fun i => z (hA i)
    have zb := fun i j => z (hB i j)
    simpa only [za, zb, zero_mul, zero_add, Finset.sum_const_zero, sub_zero] using hg i
  · intro hg
    exact ⟨fun _ => 0, fun _ _ => 0, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun i => by simpa using hg i⟩

theorem graded_criterion (h : FirstFallNext d s) : FirstFall d s (d+1) := by
  have hd := h.1
  have hmin := least_fall h
  refine ⟨fun t => leDeg_iff_mem_squarefreeSpan.mp (h.2.1 t), ?_, ?_, ?_⟩
  · intro w hw
    apply h.2.2.1 w
    rcases hw with hw | ⟨b,hb,hb'⟩
    · rw [hw]; exact LeDeg.zero _
    · exact (leDeg_iff_mem_squarefreeSpan.mpr hb').mono (by omega)
  · obtain ⟨h1,_,g,hg,⟨i,hi⟩,he⟩ := hmin.1
    exact ⟨h1,g,hg,fun ht => hi ((trivial_below (by omega)).mp ht i),he⟩
  · rintro j ⟨hj,g,hg,ht,he⟩
    by_contra! hlt
    rw [trivial_below (by omega)] at ht
    exact (Nat.not_le.mpr hlt) (hmin.2 (show EarlyFall d s j from ⟨hj,by omega,g,hg,not_forall.mp ht,he⟩))

theorem sharp_first_fall : Attainment := by
  intro K _ _ _ n m k hcard hm hk hkn hsize
  obtain ⟨ν,hν,h⟩ := original K n m k hcard hm hk hkn hsize
  exact ⟨ν,hν,fun E a c ha hc => graded_criterion (h E a c ha hc)⟩
end Semaev
