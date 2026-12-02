import ActiveSignDyadicSound
import RepositoryStrictHalfWindows

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open Polynomial LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns

private theorem binaryLt_sound {p pe q qe : ℕ} (h : binaryLt p pe q qe=true) :
    modulus p pe < modulus q qe := by
  unfold binaryLt at h
  have he := of_decide_eq_true h
  simp only [Nat.shiftLeft_eq] at he
  simp only [modulus]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast he

private def lowerModulus (w : ActiveWindow) : ℝ := modulus w.lower.numerator w.lower.bits
private def upperModulus (w : ActiveWindow) : ℝ := modulus w.upper.numerator w.upper.bits

private theorem window_sound (rank : ℕ) (p q : List ℕ) (hp : rowShapeOK p=true) (hq : rowShapeOK q=true)
    (w : ActiveWindow) (h : activeWindowOK rank p q w=true) :
    let P := ofCoeffs (p.map Int.ofNat)
    let Q := ofCoeffs (q.map Int.ofNat)
    0 < lowerModulus w ∧ lowerModulus w < upperModulus w ∧ upperModulus w < 1 ∧
      P.eval (-lowerModulus w) * P.eval (-upperModulus w) < 0 ∧
      0 < (-1:ℝ)^(rank+1)*Q.eval (-lowerModulus w) ∧
      0 < (-1:ℝ)^(rank+1)*Q.eval (-upperModulus w) := by
  simp only [activeWindowOK,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hzero,hord⟩,hone⟩,hla⟩,hlb⟩,hsa⟩,hsb⟩ := h
  have ha := active_sign_sound (odd rank) p hp _ _ _ _ hla
  have hb := active_sign_sound (!odd rank) p hp _ _ _ _ hlb
  refine ⟨?_,binaryLt_sound hord,?_,?_,?_,?_⟩
  · simpa only [modulus, Nat.cast_zero,zero_div,lowerModulus] using binaryLt_sound hzero
  · simpa only [modulus,Nat.cast_one,pow_zero,div_one,upperModulus] using binaryLt_sound hone
  · dsimp only [lowerModulus,upperModulus]
    cases he : odd rank
    · simp [he,sign] at ha hb
      exact mul_neg_of_pos_of_neg ha hb
    · simp [he,sign] at ha hb
      exact mul_neg_of_neg_of_pos ha hb
  · simpa only [sign_odd,lowerModulus] using active_sign_sound (odd (rank+1)) q hq _ _ _ _ hsa
  · simpa only [sign_odd,upperModulus] using active_sign_sound (odd (rank+1)) q hq _ _ _ _ hsb

private theorem window_index {p q : List ℕ} {windows : List ActiveWindow}
    (h : activeWindowBlockOK 0 p q windows=true) {i : ℕ} (hi : i<windows.length) :
    activeWindowOK i p q windows[i]=true := by
  unfold activeWindowBlockOK at h
  have hz : i < (windows.zipIdx 0).length := by simpa only [List.length_zipIdx] using hi
  have hw := List.all_eq_true.mp h (windows.zipIdx 0)[i] (List.getElem_mem hz)
  simpa only [List.getElem_zipIdx,zero_add] using hw

private theorem adjacent_moduli {windows : List ActiveWindow} (h : activeAdjacentOK windows=true)
    {i : ℕ} (hi : i+1<windows.length) :
    upperModulus (windows[i]'(by omega)) < lowerModulus windows[i+1] := by
  unfold activeAdjacentOK at h
  have hh : i < (windows.zip (windows.drop 1)).length := by
    simp only [List.length_zip,List.length_drop,Nat.lt_min]
    omega
  have hw := List.all_eq_true.mp h (windows.zip (windows.drop 1))[i] (List.getElem_mem hh)
  simp only [List.getElem_zip,List.getElem_drop,Nat.add_comm 1 i] at hw
  exact binaryLt_sound hw

/-- The lighter numerical modules discharge the same whole-polynomial
witness hypotheses through the original central and reciprocal root lists. -/
theorem original_strict_and_weak_of_active_windows {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (p q : List ℕ) (hp : ofCoeffs (p.map Int.ofNat)=(enumerator n k).divX)
    (hq : ofCoeffs (q.map Int.ofNat)=(enumerator (n+1) k).divX)
    (hshapeP : rowShapeOK p=true) (hshapeQ : rowShapeOK q=true)
    (windows : List ActiveWindow) (hlen : windows.length=(n-2)/2)
    (hw : activeWindowBlockOK 0 p q windows=true) (hjoin : activeAdjacentOK windows=true)
    (centerFirst centerStop : ℕ)
    (hcenter : Odd (n-2) → activeSignOK (odd ((n-2)/2+1)) q 1 0 centerFirst centerStop=true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let Win := Fin ((n-2)/2)
  let window (i : Win) := windows[i.val]'(by rw [hlen]; exact i.isLt)
  let l (i : Win) := lowerModulus (window i)
  let u (i : Win) := upperModulus (window i)
  have hex (i : Win) := window_sound i.val p q hshapeP hshapeQ (window i) (window_index hw (by rw [hlen]; exact i.isLt))
  have hnear (i j : Win) (hij : i.val+1=j.val) : u i < l j := by
    have he : (((window j)) : ActiveWindow) = windows[i.val+1]'(by rw [hij,hlen]; exact j.isLt) := by
      simp only [window,hij]
    change upperModulus (window i) < lowerModulus (window j)
    rw [he]
    exact adjacent_moduli hjoin (by rw [hij,hlen]; exact j.isLt)
  have aux (D : ℕ) (f : Fin D → ℝ)
      (step : ∀ i j : Fin D, i.val+1=j.val → f i < f j) : StrictMono f := by
    cases D with
    | zero => intro i; exact Fin.elim0 i
    | succ D => exact Fin.strictMono_iff_lt_succ.mpr (fun i => step i.castSucc i.succ rfl)
  have hmono : StrictMono l := aux _ l (fun i j hj => (hex i).2.1.trans (hnear i j hj))
  apply original_strict_and_weak_of_half_axis_windows hk hn l u
  · exact fun i => (hex i).1
  · exact fun i => (hex i).2.2.1
  · intro i j hij
    let after : Win := ⟨i.val+1,by have hi : i.val<j.val := hij; have := j.isLt; omega⟩
    have hafter : after ≤ j := Nat.succ_le_of_lt (show i.val<j.val from hij)
    exact (hnear i after rfl).trans_le (hmono.monotone hafter)
  · intro i
    exact Or.inr ⟨(hex i).2.1,by simpa only [hp] using (hex i).2.2.2.1⟩
  · exact fun i => by simpa only [hq] using (hex i).2.2.2.2.1
  · exact fun i => by simpa only [hq] using (hex i).2.2.2.2.2
  · intro ho
    simpa only [modulus,Nat.cast_one,pow_zero,div_one,sign_odd,hq] using
      active_sign_sound (odd ((n-2)/2+1)) q hshapeQ 1 0 centerFirst centerStop (hcenter ho)

#print axioms original_strict_and_weak_of_active_windows
end RepositoryQuotientAudit
