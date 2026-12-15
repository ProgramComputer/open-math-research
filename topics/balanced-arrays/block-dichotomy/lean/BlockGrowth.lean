import BlockSlack
import Mathlib.Data.Finset.Lattice.Fold

/-! Comparing products of numbers of arrays by their integer bases. -/
namespace Blocks
open Finset

theorem progression (d r M : ℕ) (hr : 0 < r) (h : ¬ r ∣ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, ∀ j ≤ M, p+r*j+2 ≤ top n d r ∧
      base n d r (p+r*j+1)^2 < base n d r (p+r*j) * base n d r (p+r*j+2) := by
  obtain ⟨i,hi,hj⟩ := corner d r hr h
  let S := d+r
  have hS : 0 < S := by unfold S; omega
  let H := (range (S*(M+2))).sup (fun b => limit d r b i)
  refine ⟨(H+1+(M+1))*S, ?_⟩
  intro n hn
  have hdiv := (Nat.le_div_iff_mul_le hS).mpr hn
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le
    (show M+1 ≤ n/S by omega)
  have eq := Nat.div_add_mod n S
  rw [ht] at eq
  have ht' : H < t := by omega
  refine ⟨r*t+i, ?_⟩
  intro j hjm
  let b := S*(M+1-j)+n%S
  have hb : d+r ≤ b := by
    have hh := Nat.mul_le_mul_left S (show 1 ≤ M+1-j by omega)
    rw [mul_one] at hh
    exact hh.trans (Nat.le_add_right _ _)
  have hb' : b < S*(M+2) := by
    have h1 := Nat.mul_le_mul_left S (show M+1-j ≤ M+1 by omega)
    have h2 := Nat.mod_lt n hS
    unfold b
    rw [show S*(M+2)=S*(M+1)+S by ring]
    omega
  have hlim : limit d r b i ≤ H :=
    Finset.le_sup (f:=fun x => limit d r x i) (mem_range.mpr hb')
  have heq : n = (d+r)*(t+j)+b := by
    change n = S*(t+j)+(S*(M+1-j)+n%S)
    rw [← Nat.add_assoc, ← Nat.mul_add, show t+j+(M+1-j)=M+1+t by omega]
    exact eq.symm
  rw [heq, show r*t+i+r*j=r*(t+j)+i by ring]
  refine ⟨?_, reverse_base d r b i (t+j) hr hb hi hj (by omega)⟩
  rw [Nat.add_assoc]
  exact fit d r b (i+2) (t+j) hr hb hi

private theorem binom_lower (x m : ℕ) :
    (m+1)*x^m + x^(m+1) ≤ (x+1)^(m+1) := by
  induction m with
  | zero => simp [Nat.add_comm]
  | succ m ih =>
    calc
      _ = ((m+1)*x^m + x^(m+1))*x + x^(m+1) := by ring
      _ ≤ (x+1)^(m+1)*x + (x+1)^(m+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right x ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring

private theorem amplify {x y C L : ℕ} (h : x < y) (hL : C*x < L) :
    C*x^L < y^L := by
  cases L with
  | zero => omega
  | succ m =>
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), mul_zero]
      exact Nat.pow_pos (by omega)
    calc
      _ = C*x*x^m := by ring
      _ < (m+1)*x^m := Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos (by omega))
      _ ≤ _ := Nat.le_add_right _ (x^(m+1))
      _ ≤ _ := binom_lower x m
      _ ≤ _ := Nat.pow_le_pow_left h _

noncomputable def width (n d r B : ℕ) :=
  1 + (range (top n d r + 1)).sup (fun i =>
    B * Fintype.card (Special n d)^2 * (base n d r i)^2)

theorem wide (n d r B L : ℕ) (hw : width n d r B ≤ L) : 0 < L := by
  unfold width at hw
  omega

theorem compare_pairs (n d r B L i j k l : ℕ)
    (hr : 0 < r) (hd : r ≤ d) (hw : width n d r B ≤ L)
    (hi : i ≤ top n d r) (hj : j ≤ top n d r)
    (h : base n d r i * base n d r j < base n d r k * base n d r l) :
    B * count n d r L i * count n d r L j < count n d r L k * count n d r L l := by
  have hL := wide _ _ _ _ _ hw
  let q := Fintype.card (Special n d)
  have aux (u : ℕ) (hu : u ≤ top n d r) : B*q^2*(base n d r u)^2 < L := by
    apply lt_of_lt_of_le _ hw
    unfold width
    rw [add_comm]
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f:=fun x => B*q^2*base n d r x ^ 2) (mem_range.mpr (Nat.lt_succ_of_le hu)))
  have hlt : B*q^2*(base n d r i * base n d r j) < L := by
    rcases le_total (base n d r i) (base n d r j) with e|e
    · apply lt_of_le_of_lt _ (aux j hj)
      rw [sq (base n d r j)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
    · apply lt_of_le_of_lt _ (aux i hi)
      rw [sq (base n d r i)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)
  have b := fun x => bounds n d r L x hr hd hL
  calc
    _ ≤ B * (q*base n d r i^L) * (q*base n d r j^L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left B (b i).2) (b j).2
    _ = B*q^2 * (base n d r i * base n d r j)^L := by rw [mul_pow]; ring
    _ < (base n d r k * base n d r l)^L := amplify h hlt
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul (b k).1 (b l).1

end Blocks
