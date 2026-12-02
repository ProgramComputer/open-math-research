import IntermediateScaleOrder
import IntermediateOriginalWindow

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- The chosen intermediate windows give an increasing list of true old
root moduli. Every root has the strict successor sign and precedes the
first interior sample. -/
theorem original_intermediate_exterior_roots_from_two {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 20*k) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  have sector : (4*k ≤ n ∧ n ≤ 20*k) ∨ (2*k ≤ n ∧ n ≤ 4*k) := by omega
  let H := uniformJoinRank n
  let u := intermediateExteriorScale n k
  have pos {h : ℕ} (hh : 0 < h) (hH : h ≤ H) : 0 < u h :=
    intermediate_scale_pos_from_two hn hN hc hK hh hH
  have gap {h : ℕ} (hh : 0 < h) (hH : h+1 ≤ H) : 20*u h < u (h+1) :=
    intermediate_scale_gap_from_two hn hN hc hK hh hH
  have increasing {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : b ≤ H → u a ≤ u b := by
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b hab ih =>
      intro hH
      have hs := gap (h:=b) (by omega) hH
      have hp := pos (h:=b) (by omega) (by omega)
      exact (ih (by omega)).trans (by linarith only [hp,hs])
  have each (i : Fin H) : ∃ w ∈ Set.Ioo ((17/20:ℝ)*u (i.val+1)) ((23/20:ℝ)*u (i.val+1)),
      (enumerator n k).eval (-w) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-w) :=
    original_signed_window_from_two hn hN sector (Nat.succ_pos i.val) i.isLt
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
    have hpos := pos ha (by omega)
    have hsep : (23/20:ℝ)*u a < (17/20:ℝ)*u b := by linarith only [hgap,hchain,hpos]
    exact (hf i).1.2.trans (hsep.trans (hf j).1.1)
  · intro i
    have hH : i.val+1 ≤ H := i.isLt
    have hu := pos (Nat.succ_pos i.val) hH
    have last := increasing (Nat.succ_pos i.val) hH (le_refl H)
    have hcap := mul_le_mul_of_nonneg_left last (by norm_num : (0:ℝ) ≤ 23/20)
    have hpos : 0 < (17/20:ℝ)*u (i.val+1) := mul_pos (by norm_num) hu
    exact ⟨hpos.trans (hf i).1.1,((hf i).1.2.trans_le hcap).trans
      (intermediate_last_scale_cap_from_two hn hN hc hK), (hf i).2⟩

theorem original_exterior_roots_on_extended_ranges {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (sector : (4*k ≤ n ∧ n ≤ 20*k) ∨ ((3300 ≤ n ∧ 1500 ≤ k) ∧ 2*k ≤ n ∧ n ≤ 4*k)) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) :=
  original_intermediate_exterior_roots_from_two hn hN (by omega) (by omega)

theorem original_exterior_roots_on_both_ranges {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (sector : (4*k ≤ n ∧ n ≤ 20*k) ∨ (6000 ≤ n ∧ 2*k ≤ n ∧ n ≤ 4*k)) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  apply original_exterior_roots_on_extended_ranges hn hN
  rcases sector with old | ⟨hl,hr,hu⟩
  · exact Or.inl old
  · exact Or.inr ⟨⟨by omega,by omega⟩,hr,hu⟩

theorem original_intermediate_exterior_roots {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) :=
  original_exterior_roots_on_both_ranges hn hN (Or.inl ⟨hc,hK⟩)

#check original_intermediate_exterior_roots_from_two
#print axioms original_intermediate_exterior_roots_from_two
#print axioms original_exterior_roots_on_extended_ranges
#check original_exterior_roots_on_both_ranges
#print axioms original_exterior_roots_on_both_ranges
#check original_intermediate_exterior_roots
#print axioms original_intermediate_exterior_roots
end RepositoryQuotientAudit
