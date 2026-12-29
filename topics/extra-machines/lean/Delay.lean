import Hits
import Comparison

/-! Long delay of a single batch beats the explicit offline schedule.
All common release dates are kept in the comparison. -/

noncomputable section
namespace Extra
open Finset
variable {Ω : Type} {m n i : ℕ} {x : Input} {t : ℝ} {A : Ω → Policy m n}

lemma delayed (h : Past i t x) (hn : 2 * size (i+1) ≤ n)
    {w : Ω} (hd : w ∈ late A x i t) :
    base (stop x i n t) + size (i+1) * (dur (size i) / 8) ≤
      (stop x i n t).total ((A w).run (stop x i n t)) := by
  let y := stop x i n t
  let f := fun j => (A w).run y j + y.len j - y.rel j
  let b := block (i+1) (size (i+1))
  have hy : y.legal n := legalStop h hn
  have hb : b ⊆ y.jobs := fun _ hj => mem_union_left _ (mem_union_right _ hj)
  have a : ∀ j ∈ y.jobs, 0 ≤ f j := by
    intro j hj
    exact sub_nonneg.mpr (((A w).ok y hy).1 j hj |>.trans
      (le_add_of_nonneg_right (hy.2.1 j hj).2.1.le))
  have e : ∀ j ∈ b, dur (size i)/8 ≤ f j := by
    intro j hj
    obtain ⟨jm,jr,_⟩ := fromNew (x := x) (t := t) hj
    have hr : y.rel j = t := (realNames h j jm).2.1.trans jr
    have hs : t + dur (size i)/8 ≤ (A w).run y j := hd j hj
    unfold f
    rw [hr]
    linarith [(hy.2.1 j (hb hj)).2.1]
  have g : ∑ _j ∈ b, dur (size i)/8 ≤ ∑ j ∈ y.jobs, f j :=
    (sum_le_sum e).trans (sum_le_sum_of_subset_of_nonneg hb (fun j hj _ => a j hj))
  simp only [b,sum_const,card_block,nsmul_eq_mul] at g
  unfold f at g
  rw [sum_sub_distrib] at g
  change base y + _ ≤ y.total ((A w).run y)
  rw [add_comm]
  exact le_sub_iff_add_le.mp g
def Loss (n : ℕ) (cost : Input → ℝ) :=
  ∃ (x : Input) (s : Start), x.legal n ∧ x.serial s ∧
    (1 + 1 / (n : ℝ)) * x.total s < cost x

lemma stopBad {L : Law Ω} {cost : Input → ℝ} (hl : Threshold Ω A L cost)
    (h : Past i t x) (hn : 2 * size (i+1) ≤ n)
    (hd : dur (size i) / 2 ≤ L.p (late A x i t)) : Loss n cost := by
  obtain ⟨s,hs,ha,hb⟩ := compareStop h hn
  have hn0 : 0 < n := by have := size_pos (i+1); omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hc : 0 ≤ (size (i+1) : ℝ) * (dur (size i) / 8) := by
    have := dur_pos (size_pos i)
    positivity
  have hh := hl _ (legalStop h hn) _ _ hc (fun _ hw => delayed h hn hw)
  have e := mul_le_mul_of_nonneg_left hd hc
  rw [delay_cost] at e
  have a : 1 ≤ (size i : ℝ) := by exact_mod_cast size_pos i
  have b : (stop x i n t).total s / n ≤ 3 := (div_le_iff₀ hnr).mpr hb
  refine ⟨_,s,legalStop h hn,hs,?_⟩
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

end Extra
end
