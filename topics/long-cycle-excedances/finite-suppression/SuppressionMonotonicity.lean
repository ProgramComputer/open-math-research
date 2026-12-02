import RepositoryColorAlpha
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.FiniteSuppression
open LongCycleExcedances.ColorAnchor

/-- The fraction of words and color permutations for which each cycle has load at least k. -/
def acceptance (n p k : ℕ) : ℝ := realCount n p k/(p:ℝ)^n

private theorem acceptance_mono_step {n p k : ℕ} (hp : 0 < p) :
    acceptance n p k ≤ acceptance (n+1) p k := by
  let extend (x : Accepted n p k × Fin p) : Accepted (n+1) p k := by
    let word := Fin.snoc (α:=fun _ => Fin p) x.1.val.1 x.2
    refine ⟨(word,x.1.val.2),fun c => (x.1.property c).trans ?_⟩
    unfold load
    let cast (i : {i : Fin n // x.1.val.2.SameCycle c (x.1.val.1 i)}) :
        {i : Fin (n+1) // x.1.val.2.SameCycle c (word i)} :=
      ⟨i.val.castSucc, by simpa only [word,Fin.snoc_castSucc] using i.property⟩
    exact Nat.card_le_card_of_injective cast (fun a b h =>
      Subtype.ext (Fin.castSucc_injective n (congrArg Subtype.val h)))
  have injective : Function.Injective extend := by
    intro a b he
    have hword : Fin.snoc (α:=fun _ => Fin p) a.1.val.1 a.2 =
        Fin.snoc (α:=fun _ => Fin p) b.1.val.1 b.2 :=
      congrArg (fun z : Accepted (n+1) p k => z.val.1) he
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · funext i
        simpa only [Fin.snoc_castSucc] using congrFun hword i.castSucc
      · exact congrArg (fun z : Accepted (n+1) p k => z.val.2) he
    · simpa only [Fin.snoc_last] using congrFun hword (Fin.last n)
  have hcount := Nat.card_le_card_of_injective extend injective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin p),Fintype.card_fin] at hcount
  have P : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hcount' : (Nat.card (Accepted n p k):ℝ)*p ≤ Nat.card (Accepted (n+1) p k) :=
    by exact_mod_cast hcount
  unfold acceptance
  rw [←accepted_probability_eq_realCount,←accepted_probability_eq_realCount,
    ←mul_div_mul_right _ _ P.ne',pow_succ,←mul_assoc]
  exact div_le_div_of_nonneg_right hcount' (by positivity)

theorem acceptance_mono_size {n m p k : ℕ} (hp : 0 < p) (hnm : n ≤ m) :
    acceptance n p k ≤ acceptance m p k := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (acceptance_mono_step hp)

theorem acceptance_antitone_cutoff {n p k K : ℕ} (hk : k ≤ K) :
    acceptance n p K ≤ acceptance n p k := by
  let transfer (x : Accepted n p K) : Accepted n p k :=
    ⟨x.val,fun c => hk.trans (x.property c)⟩
  have h := Nat.card_le_card_of_injective transfer (fun a b he =>
    Subtype.ext (congrArg (fun z : Accepted n p k => z.val) he))
  unfold acceptance
  rw [←accepted_probability_eq_realCount,←accepted_probability_eq_realCount]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def transformError (n p : ℕ) : ℝ := 2*(n:ℝ)*(1-1/(p:ℝ))^n

theorem transform_error_antitone_size {m n p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (hmn : m ≤ n) :
    transformError n p ≤ transformError m p := by
  have P : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have P1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hbase : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one P).mpr P1)
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hcast : (p:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show p ≤ n+1 by omega)
    have hf : (1:ℝ) ≤ ((n:ℝ)+1)/p := (le_div_iff₀ P).mpr (by simpa using hcast)
    have main : ((n:ℝ)+1)*(1-1/(p:ℝ)) ≤ n := by
      rw [mul_sub,mul_one,mul_one_div]
      linarith only [hf]
    apply le_trans _ ih
    unfold transformError
    push_cast
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right main (show 0 ≤ 2*(1-1/(p:ℝ))^n by positivity)
    linarith only [h]

#print axioms acceptance_mono_size
#print axioms acceptance_antitone_cutoff
#print axioms transform_error_antitone_size
end OpenMathResearch.FiniteSuppression
