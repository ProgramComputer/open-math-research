import BoxStatement
import BoxPolynomial
import BoxVolume
import BoxSufficient

namespace BoxShift

theorem threshold {m D p H : ℕ} (hm : 2 ≤ m) (hD : 0 < D) (hp : 1 < p) (hH : 1 < H)
    {f : MvPolynomial (Fin m) ℤ} (hf : TopBox D f) :
    Passes D p H f ↔ H ^ capacity m D < p^2 := by
  refine ⟨?_,sufficient hm hD hp hH hf⟩
  rintro ⟨t,M,u,k,ht,fit,pos,lt⟩
  by_contra! bad
  exact (not_le_of_gt lt) (natAbs_det_scaledShiftMatrix_ge M f hf.1 u k ht fit hp hH bad
    (Int.natAbs_pos.mp pos))

theorem original : claim := by
  intro m hm
  have hd : 0 < 2^(m-1) := Nat.pow_pos (by decide)
  refine ⟨upper _ _,sharp hm hd,?_⟩
  intro A B c p H hp hH
  exact threshold hm hd hp hH (Semaev.topBox (by omega) A B c)

theorem secp256k1 : secpClaim := by
  intro m H c hm h
  have hp : 1 < secpModulus := by decide
  obtain ⟨hH,hge⟩ := exceeds hm hp h
  intro pass
  exact (not_lt_of_ge hge) (((original m hm).2.2 0 7 c secpModulus H hp hH).mp pass)

#print axioms original
#print axioms secp256k1
end BoxShift
