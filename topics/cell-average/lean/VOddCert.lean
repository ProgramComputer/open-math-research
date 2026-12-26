import VFormula

/-! The cleared odd difference has 97 positive coefficients.
Lean checks the polynomial identity and the sign separately. -/
noncomputable section
namespace CellAverage

set_option maxHeartbeats 6500000 in
theorem vOddPos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let i := a+1
    let j := b+1
    let m := i+j
    0 < vDiff 32 vOdd (m-1) i j (4*vON m i j) (3*vOD m i j) * (m-1)^2 := by
  let z : ℝ :=
      (7680 + 69192*b + 198408*b^2 + 262194*b^3 + 172104*b^4 + 50976*b^5 + 4062*b^6 + 132*b^7 +
        210*b^8 + 18*b^9 + 72*b^10 + 24*b^11) +
      a*(61056 + 535490*b + 1464565*b^2 + 1896106*b^3 + 1396950*b^4 + 769067*b^5 + 447968*b^6 +
        234501*b^7 + 76669*b^8 + 13048*b^9 + 1052*b^10 + 48*b^11) +
      a^2*(193224 + 1648420*b + 4102395*b^2 + 4624598*b^3 + 2829542*b^4 + 1333992*b^5 +
        780253*b^6 + 394972*b^7 + 108936*b^8 + 12704*b^9 + 336*b^10) +
      a^3*(322974 + 2729743*b + 6021404*b^2 + 5472290*b^3 + 2245020*b^4 + 676429*b^5 +
        524341*b^6 + 303273*b^7 + 74408*b^8 + 6524*b^9 + 112*b^10) +
      a^4*(313671 + 2741922*b + 5296760*b^2 + 3636291*b^3 + 656901*b^4 + 26849*b^5 + 276712*b^6 +
        170046*b^7 + 32880*b^8 + 1816*b^9) +
      a^5*(181257 + 1780526*b + 3045741*b^2 + 1572313*b^3 + 57635*b^4 + 39498*b^5 + 164032*b^6 +
        62712*b^7 + 6384*b^8) +
      a^6*(60228 + 775667*b + 1232719*b^2 + 566902*b^3 + 89926*b^4 + 87688*b^5 + 56632*b^6 +
        9248*b^7) +
      a^7*(9813 + 228123*b + 363049*b^2 + 185571*b^3 + 64884*b^4 + 30708*b^5 + 6656*b^6) +
      a^8*(459 + 43291*b + 72354*b^2 + 40850*b^3 + 14184*b^4 + 2856*b^5) +
      a^9*(498 + 5170*b + 8072*b^2 + 4328*b^3 + 928*b^4) +
      a^10*(432 + 656*b + 384*b^2 + 160*b^3) +
      a^11*(96 + 96*b)
  have hz : 0 < z := by unfold z; positivity
  intro i j m
  apply hz.trans_eq
  unfold vDiff vC vOdd vON vOD
  unfold m i j z
  ring

end CellAverage
