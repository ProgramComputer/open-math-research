import SmallRowScaleOrder

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- A family of isolated signed windows, all below a specified angular
sample, gives one increasing family below that same sample. -/
theorem original_ordered_roots_before_sample {n k : ℕ} (hn : 251≤n)
    (hk : 2≤k) (hkn : k≤n) {b : ℝ}
    (cap : (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) < b)
    (each : ∀ i : Fin (uniformJoinRank n),
      let u := intermediateExteriorScale n k (i.val+1)
      ∃ w ∈ Set.Ioo ((17/20:ℝ)*u) ((23/20:ℝ)*u),
        (enumerator n k).eval (-w) = 0 ∧
        0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-w)) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < b ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  let H := uniformJoinRank n
  let u := intermediateExteriorScale n k
  have pos {h : ℕ} (hh : 0 < h) (hH : h ≤ H) : 0 < u h :=
    small_row_scale_pos hn hk hkn hh hH
  have gap {h : ℕ} (hh : 0 < h) (hH : h+1 ≤ H) : (23/20:ℝ)*u h < (17/20:ℝ)*u (h+1) :=
    small_row_scale_separated hn hk hkn hh hH
  have increasing {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : b ≤ H → u a ≤ u b := by
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b hab ih =>
      intro hH
      have hs := gap (h:=b) (by omega) hH
      have hp := pos (h:=b) (by omega) (by omega)
      exact (ih (by omega)).trans (by linarith only [hp,hs])
  choose f hf using each
  refine ⟨f,?_,?_⟩
  · intro i j hij
    let a := i.val+1
    let b := j.val+1
    have ha : 0 < a := Nat.succ_pos _
    have hb : b ≤ H := j.isLt
    have hab : a+1 ≤ b := Nat.succ_le_succ (show i.val < j.val from hij)
    have hgap := gap ha (hab.trans hb)
    have hchain := increasing (show 0 < a+1 by omega) hab hb
    have hsep : (23/20:ℝ)*u a < (17/20:ℝ)*u b :=
      hgap.trans_le (mul_le_mul_of_nonneg_left hchain (by norm_num))
    exact (hf i).1.2.trans (hsep.trans (hf j).1.1)
  · intro i
    have hH : i.val+1 ≤ H := i.isLt
    have hu := pos (Nat.succ_pos i.val) hH
    have last := increasing (Nat.succ_pos i.val) hH (le_refl H)
    have hcap := mul_le_mul_of_nonneg_left last (by norm_num : (0:ℝ) ≤ 23/20)
    have hpos : 0 < (17/20:ℝ)*u (i.val+1) := mul_pos (by norm_num) hu
    exact ⟨hpos.trans (hf i).1.1,((hf i).1.2.trans_le hcap).trans
      cap, (hf i).2⟩

#print axioms original_ordered_roots_before_sample
end RepositoryQuotientAudit
