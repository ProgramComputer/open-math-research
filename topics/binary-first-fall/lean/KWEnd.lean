import KWExact
import KWSolution
import KWBridge

namespace Semaev
variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem constant_of_zero {f : Functions ι (ZMod 2)}
    (h : LeDeg 0 f) (x : ι → ZMod 2) : f x = f 0 := by
  generalize he : 0 = e at h
  induction h with
  | const => rfl
  | add _ _ ih ih' => simp only [Pi.add_apply, ih he, ih' he]
  | smul _ _ ih => simp only [Pi.smul_apply, ih he]
  | lin_mul => omega

theorem least_fall {d : ℕ} {s : Fin n → Functions ι (ZMod 2)} (h : FirstFallNext d s) :
    IsLeast {j | EarlyFall d s j} (d+1) := by
  obtain ⟨hd,_,h0,u,⟨t,i,hi⟩,hu⟩ := h
  constructor
  · refine ⟨by omega, by omega, fun j => lin (u j), ?_, ⟨t, ?_⟩, ?_⟩
    · intro j
      rw [show d+1-d = 1 by omega]
      exact leDeg_iff_mem_squarefreeSpan.mp (LeDeg.lin _)
    · rintro (he | ⟨b,hb,hb'⟩)
      · exact multiplier_nonzero _ i hi he
      · have hb0 : b = 0 := by omega
        subst b
        apply multiplier_nonzero _ i hi
        funext x
        change lin (u t) ∈ squarefreeSpan 0 at hb'
        rw [constant_of_zero (leDeg_iff_mem_squarefreeSpan.mpr hb') x]
        simp [lin]
    · exact Or.inr ⟨d, by omega, leDeg_iff_mem_squarefreeSpan.mp hu⟩
  · rintro j ⟨hjd,_,g,hg,⟨t,ht⟩,he⟩
    by_contra! hj
    have ej : j = d := by omega
    subst j
    simp only [Nat.sub_self] at hg ht
    have eg (i : Fin n) (x : ι → ZMod 2) : g i x = g i 0 :=
      constant_of_zero (leDeg_iff_mem_squarefreeSpan.mpr (hg i)) x
    have el : LeDeg (d-1) (∑ i, g i * s i) := by
      rcases he with he | ⟨b,hb,hb'⟩
      · rw [he]; exact LeDeg.zero _
      · exact (leDeg_iff_mem_squarefreeSpan.mpr hb').mono (by omega)
    have eq : (∑ i, g i * s i) = ∑ i, g i 0 • s i := by
      apply Finset.sum_congr rfl
      intro i _
      funext x
      rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, eg]
    rw [eq] at el
    exact ht (.inl (funext fun x => (eg t x).trans (h0 _ el t)))

theorem exact_bound : ExactBound := by
  intro K _ _ _ n m k hcard hm hk hkn hsize
  obtain ⟨ν,hν,h⟩ := original K n m k hcard hm hk hkn hsize
  refine ⟨ν,hν,fun E a c ha hc => ?_⟩
  have e := h E a c ha hc
  exact ⟨fun j => leDeg_iff_mem_squarefreeSpan.mp (e.2.1 j), least_fall e⟩
end Semaev
