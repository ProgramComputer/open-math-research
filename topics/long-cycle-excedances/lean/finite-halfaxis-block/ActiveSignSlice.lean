import ActiveSignTails

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns

/-- The active block bounds the requested sign of the full polynomial when
the omitted ends have favorable parity. This uses checked coefficient
log-concavity and no root property of the full row. -/
theorem signed_slice_lower (row : List ℕ) (hshape : rowShapeOK row = true) {y : ℝ} (hy : 0 < y)
    {first stop : ℕ} (horder : first ≤ stop) (hstop : stop ≤ row.length) (negative : Bool)
    (hleft : first < 2 ∨ amplitude row y (first-2) ≤ amplitude row y (first-1))
    (hright : row.length ≤ stop+1 ∨ amplitude row y (stop+1) ≤ amplitude row y stop)
    (hparLeft : first=0 ∨ Bool.xor negative (odd (first-1))=false)
    (hparRight : row.length ≤ stop ∨ Bool.xor negative (odd stop)=false) :
    y^first*(sign (Bool.xor negative (odd first))*evaluate (-y) ((row.drop first).take (stop-first))) ≤
      sign negative*evaluate (-y) row := by
  let p := row.take first
  let m := (row.drop first).take (stop-first)
  let t := row.drop stop
  let hp := weightedTerms y 0 p
  let ht := weightedTerms y stop t
  have hpLen : p.length=first := by simp [p,List.length_take,Nat.min_eq_left (horder.trans hstop)]
  have hmLen : m.length=stop-first := by
    have hd : stop-first ≤ row.length-first := by omega
    simp [m,List.length_take,List.length_drop,Nat.min_eq_left hd]
  have htail : (row.drop first).drop (stop-first) = t := by
    rw [List.drop_drop,Nat.add_sub_of_le horder]
  have hlist : row=p++(m++t) := by
    have hm : m++t=row.drop first := by
      dsimp only [m]
      rw [←htail,List.take_append_drop]
    rw [hm]
    exact (List.take_append_drop first row).symm
  have hw : weightedTerms y 0 row = hp++(weightedTerms y first m++ht) := by
    calc
      _ = weightedTerms y 0 (p++(m++t)) := congrArg (weightedTerms y 0) hlist
      _ = _ := by
        simp only [hp,ht,weightedTerms_append,zero_add,hpLen,hmLen,Nat.add_sub_of_le horder]
  have e : evaluate (-y) row = alternatingSum hp+(-1:ℝ)^first*(y^first*evaluate (-y) m)+
      (-1:ℝ)^stop*alternatingSum ht := by
    calc
      _ = alternatingSum (weightedTerms y 0 row) := by
        simpa only [pow_zero,one_mul] using (weightedTerms_evaluate y 0 row).symm
      _ = alternatingSum hp+(-1:ℝ)^first*(y^first*evaluate (-y) m+
          (-1:ℝ)^(stop-first)*alternatingSum ht) := by
        rw [hw,alternatingSum_append,alternatingSum_append, show hp.length=first by simpa [hp] using hpLen,
          weightedTerms_length,hmLen,weightedTerms_evaluate y first m]
      _ = _ := by
        have hpow : (-1:ℝ)^first * (-1:ℝ)^(stop-first) = (-1:ℝ)^stop := by
          rw [←pow_add,Nat.add_sub_of_le horder]
        rw [mul_add,←mul_assoc ((-1:ℝ)^first) ((-1:ℝ)^(stop-first)) (alternatingSum ht),hpow]
        ring
  have e' : sign negative*evaluate (-y) row = sign negative*alternatingSum hp+
      y^first*(sign (Bool.xor negative (odd first))*evaluate (-y) m)+
      sign negative*(-1:ℝ)^stop*alternatingSum ht := by
    rw [e,sign_xor,sign_odd]
    ring
  have hH := low_degree_nonnegative row hshape hy (horder.trans hstop) negative hleft hparLeft
  have hT := high_degree_nonnegative row hshape hy negative hright hparRight
  change 0 ≤ sign negative*alternatingSum hp at hH
  change 0 ≤ sign negative*(-1:ℝ)^stop*alternatingSum ht at hT
  change y^first*(sign (Bool.xor negative (odd first))*evaluate (-y) m) ≤ _
  rw [e']
  linarith only [hH,hT]

#print axioms signed_slice_lower
end OpenMathResearch.LongCycleExcedances.FiniteSigns
