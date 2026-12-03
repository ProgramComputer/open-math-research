import OccupationCertificate

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

def aspect (n k : ℕ) : ℚ := (n:ℚ)/k

structure Accepted (s : Slab) (x : ℚ) (k angle : ℕ) : Prop where
  lower : s.lower ≤ x
  upper : x ≤ s.upper
  minCutoff : s.minCutoff ≤ k
  maxCutoff : s.maxCutoff = 0 ∨ k ≤ s.maxCutoff
  minAngle : s.minAngle ≤ angle

abbrev PackedSlab := Sigma SlabCertificate

def metadata (data : List PackedSlab) : List Slab := data.map Sigma.fst

private theorem certificate_of_metadata {data : List PackedSlab} {s : Slab}
    (h : s ∈ metadata data) : Nonempty (SlabCertificate s) := by
  obtain ⟨r,_,he⟩ := List.mem_map.mp h
  rw [←he]
  exact ⟨r.2⟩

def HasCertificate (x : ℚ) (k angle : ℕ) : Prop :=
  ∃ s : Slab, Nonempty (SlabCertificate s) ∧ Accepted s x k angle

private theorem ratio_upper {n k p d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (h : aspect n k ≤ (p:ℚ)/d) : d*n ≤ p*k := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have h' := (div_le_div_iff₀ hk' hd').mp h
  have hn : n*d ≤ p*k := by exact_mod_cast h'
  simpa only [Nat.mul_comm n d] using hn

private theorem ratio_lower {n k p d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (h : (p:ℚ)/d ≤ aspect n k) : p*k ≤ d*n := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have h' := (div_le_div_iff₀ hd' hk').mp h
  have hn : p*k ≤ n*d := by exact_mod_cast h'
  simpa only [Nat.mul_comm n d] using hn

private theorem aspect_tile {x : ℚ} {d lo hi : ℕ} (hd : 0 < d) (hlo : lo < hi)
    (hx₁ : (lo:ℚ) ≤ (d:ℚ)*x) (hx₂ : (d:ℚ)*x ≤ hi) :
    ∃ j : ℕ, lo ≤ j ∧ j < hi ∧ (j:ℚ)/d ≤ x ∧
      x ≤ ((j+1:ℕ):ℚ)/d ∧ (x < ((j+1:ℕ):ℚ)/d ∨ x = (hi:ℚ)/d) := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  by_cases htop : (d:ℚ)*x = hi
  · have hj : hi-1+1=hi := by omega
    have hx : x = (hi:ℚ)/d := (eq_div_iff hd'.ne').2 (by simpa only [mul_comm] using htop)
    have hle : ((hi-1:ℕ):ℚ) ≤ hi := by exact_mod_cast Nat.sub_le hi 1
    exact ⟨hi-1,by omega,by omega,hx ▸ div_le_div_of_nonneg_right hle hd'.le,
      by rw [hj,hx],Or.inr hx⟩
  · let f := ⌊(d:ℚ)*x⌋
    let j := f.toNat
    have hf : (lo:ℤ) ≤ f := Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hx₁)
    have ht : f < (hi:ℤ) := Int.floor_lt.mpr (by
      simpa only [Int.cast_natCast] using lt_of_le_of_ne hx₂ htop)
    have hfj : (j:ℤ) = f := Int.toNat_of_nonneg (by omega)
    have hq : (j:ℚ) = (f:ℚ) := by exact_mod_cast hfj
    have hlow : (j:ℚ) ≤ (d:ℚ)*x := by rw [hq]; exact Int.floor_le _
    have hupp : (d:ℚ)*x < (j:ℚ)+1 := by rw [hq]; exact Int.lt_floor_add_one _
    have hh : x < ((j+1:ℕ):ℚ)/d := (lt_div_iff₀ hd').2 (by
      simpa only [Nat.cast_add,Nat.cast_one,mul_comm x (d:ℚ)] using hupp)
    exact ⟨j,by omega,by omega,(div_le_iff₀ hd').2 (by simpa only [mul_comm] using hlow),
      hh.le,Or.inl hh⟩

def boundaryCheck (data : List Slab) : Bool :=
  data.any fun r => decide (r.lower ≤ 248/83 ∧ 3 ≤ r.upper ∧ r.minCutoff ≤ 84 ∧
    r.maxCutoff = 0 ∧ r.minAngle = 0)

theorem boundary_of_check {data : List PackedSlab} (h : boundaryCheck (metadata data) = true)
    {n k a : ℕ} (hn : 251 ≤ n) (he : n+1 = 3*k) : HasCertificate (aspect n k) k a := by
  obtain ⟨r,hHas,hr⟩ := List.any_eq_true.mp h
  obtain ⟨hlo,hhi,hK,hM,hA⟩ := of_decide_eq_true hr
  have hk : 0 < k := by omega
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hx₁ : (248/83:ℚ) ≤ aspect n k := (div_le_div_iff₀ (by norm_num) hk').2 (by
    have hh : 248*k ≤ n*83 := by omega
    exact_mod_cast hh)
  have hx₂ : aspect n k ≤ 3 := (div_le_iff₀ hk').2 (by
    have hh : n ≤ 3*k := by omega
    exact_mod_cast hh)
  exact ⟨r,certificate_of_metadata hHas,⟨hlo.trans hx₁,hx₂.trans hhi,hK.trans (by omega),Or.inl hM,
    by omega⟩⟩

def smallCheck (data : List Slab) : Bool :=
  (List.range 4).all fun offset =>
    let j := offset+12
    data.any fun r => decide (r.lower ≤ (j:ℚ)/4 ∧ ((j+1:ℕ):ℚ)/4 ≤ r.upper ∧
      (r.minCutoff-1)*(j+1) < 1004 ∧ r.maxCutoff = 0 ∧ r.minAngle = 0)

theorem three_four_of_check {data : List PackedSlab} (h : smallCheck (metadata data) = true)
    {n k a : ℕ} (hn : 251 ≤ n) (hk : 0 < k) (hl : 3 ≤ aspect n k) (hu : aspect n k ≤ 4) :
    HasCertificate (aspect n k) k a := by
  obtain ⟨j,hj₁,hj₂,hjl,hju,_⟩ := aspect_tile (x:=aspect n k) (d:=4) (lo:=12) (hi:=16)
    (by decide) (by decide)
    (by change (12:ℚ) ≤ 4*aspect n k; linarith only [hl])
    (by change 4*aspect n k ≤ (16:ℚ); linarith only [hu])
  have hcover := List.all_eq_true.mp h (j-12) (List.mem_range.mpr (by omega))
  simp only [show j-12+12=j by omega] at hcover
  obtain ⟨r,hHas,hr⟩ := List.any_eq_true.mp hcover
  obtain ⟨hlo,hhi,hK,hM,hA⟩ := of_decide_eq_true hr
  have hmul := ratio_upper hk (by decide : 0<4) hju
  have hcut : r.minCutoff ≤ k := by
    by_contra! hlt
    have hx := Nat.mul_le_mul_right (j+1) (show k ≤ r.minCutoff-1 by omega)
    rw [Nat.mul_comm k (j+1)] at hx
    omega
  exact ⟨r,certificate_of_metadata hHas,⟨hlo.trans hjl,hju.trans hhi,hcut,Or.inl hM,by omega⟩⟩

def bandCheck (lo hi cutoff : ℕ) (data : List Slab) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let j := offset+lo
    data.any fun r => decide (r.lower ≤ (j:ℚ) ∧ ((j+1:ℕ):ℚ) ≤ r.upper ∧
      r.minCutoff ≤ cutoff ∧ r.maxCutoff = 0 ∧ r.minAngle = 0)

theorem band_of_check {data : List PackedSlab} {lo hi cutoff n k a : ℕ}
    (h : bandCheck lo hi cutoff (metadata data) = true)
    (hlh : lo < hi) (hk : cutoff ≤ k) (hl : (lo:ℚ) ≤ aspect n k) (hu : aspect n k ≤ hi) :
    HasCertificate (aspect n k) k a := by
  obtain ⟨j,hj₁,hj₂,hjl,hju,_⟩ := aspect_tile (d:=1) (lo:=lo) (hi:=hi)
    (by decide) hlh (by simpa using hl) (by simpa using hu)
  simp only [Nat.cast_one,div_one] at hjl hju
  have hcover := List.all_eq_true.mp h (j-lo) (List.mem_range.mpr (by omega))
  simp only [show j-lo+lo=j by omega] at hcover
  obtain ⟨r,hHas,hr⟩ := List.any_eq_true.mp hcover
  obtain ⟨hlo,hhi,hK,hM,hA⟩ := of_decide_eq_true hr
  exact ⟨r,certificate_of_metadata hHas,⟨hlo.trans hjl,hju.trans hhi,hK.trans hk,Or.inl hM,by omega⟩⟩

def HighKeys (s : Slab) (j : ℕ) : Prop :=
  s.lower ≤ (j:ℚ) ∧ ((j+1:ℕ):ℚ) ≤ s.upper ∧ s.minAngle ≤ (if j+1 ≤ 7 then 7 else 5)

instance (s : Slab) (j : ℕ) : Decidable (HighKeys s j) := by
  unfold HighKeys
  infer_instance

/-- The cutoff intervals have no gaps between the first and last eligible cutoffs. -/
def cutoffChain (j last first : ℕ) : List Slab → Bool
  | [] => decide (last < first)
  | r :: rs =>
    if HighKeys r j ∧ r.minCutoff ≤ first ∧ first ≤ r.maxCutoff then
      if last ≤ r.maxCutoff then true else cutoffChain j last (r.maxCutoff+1) rs
    else false

private theorem cutoff_chain_covers {j last first k : ℕ} {data : List Slab}
    (h : cutoffChain j last first data = true) (h₁ : first ≤ k) (h₂ : k ≤ last) :
    ∃ r ∈ data, HighKeys r j ∧ r.minCutoff ≤ k ∧ k ≤ r.maxCutoff := by
  induction data generalizing first with
  | nil =>
    have hh : last < first := of_decide_eq_true (by simpa only [cutoffChain] using h)
    omega
  | cons r rs ih =>
    unfold cutoffChain at h
    split at h
    next hrs =>
      by_cases hc : k ≤ r.maxCutoff
      · exact ⟨r,List.mem_cons_self,hrs.1,hrs.2.1.trans h₁,hc⟩
      · simp only [if_neg (show ¬last≤r.maxCutoff by omega)] at h
        obtain ⟨s,hs,hs'⟩ := ih h (by omega)
        exact ⟨s,List.mem_cons_of_mem _ hs,hs'⟩
    next => contradiction

def highCheck (data : ℕ → List Slab) : Bool :=
  (List.range 16).all fun offset =>
    let j := offset+4
    cutoffChain j (999/j) ((251+j)/(j+1)) (data j)

theorem high_angle_of_check {data : ℕ → List PackedSlab} (h : highCheck (fun j => metadata (data j)) = true)
    {n k a : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999) (hk : 0 < k)
    (hl : 4 ≤ aspect n k) (hu : aspect n k ≤ 20)
    (ha : (if aspect n k < 7 then 7 else 5) ≤ a) : HasCertificate (aspect n k) k a := by
  obtain ⟨j,hj₁,hj₂,hjl,hju,hstrict⟩ := aspect_tile (d:=1) (lo:=4) (hi:=20)
    (by decide) (by decide) (by simpa using hl) (by simpa using hu)
  have hmulL := ratio_lower hk (by decide : 0<1) hjl
  have hmulU := ratio_upper hk (by decide : 0<1) hju
  simp only [one_mul] at hmulL hmulU
  simp only [Nat.cast_one,div_one] at hjl hju hstrict
  have hstart : (251+j)/(j+1) ≤ k := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<j+1)).2
    rw [Nat.succ_mul,Nat.mul_comm k (j+1)]
    omega
  have hend : k ≤ 999/j := (Nat.le_div_iff_mul_le (by omega)).2 (by
    rw [Nat.mul_comm]
    omega)
  have hcover := List.all_eq_true.mp h (j-4) (List.mem_range.mpr (by omega))
  simp only [show j-4+4=j by omega] at hcover
  obtain ⟨r,hHas,⟨hlo,hhi,hA⟩,hK,hM⟩ := cutoff_chain_covers hcover hstart hend
  have hangle : (if j+1 ≤ 7 then 7 else 5) ≤ a := by
    by_cases hj : j+1 ≤ 7
    · have hb : ((j+1:ℕ):ℚ) ≤ 7 := by exact_mod_cast hj
      have hlt : aspect n k < 7 := by
        rcases hstrict with hs | ht
        · exact hs.trans_le hb
        · have absurd : (20:ℚ) ≤ 7 := ht.symm.le.trans (hju.trans hb)
          norm_num at absurd
      simpa only [if_pos hj,if_pos hlt] using ha
    · by_cases hlt : aspect n k < 7
      · simp only [if_neg hj]
        exact (show (5:ℕ) ≤ 7 by decide).trans (by simpa only [if_pos hlt] using ha)
      · simpa only [if_neg hj,if_neg hlt] using ha
  exact ⟨r,certificate_of_metadata hHas,⟨hlo.trans hjl,hju.trans hhi,hK,Or.inr hM,hA.trans hangle⟩⟩

#print axioms boundary_of_check
#print axioms three_four_of_check
#print axioms band_of_check
#print axioms high_angle_of_check
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
