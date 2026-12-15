import RmModel

noncomputable section
namespace Reuse

variable {V R : Type} [Fintype V] [Fintype R]

theorem fresh_coordinate [DecidableEq V] (p : V → R → ℝ) (hp : ∀ v, ∑ i, p v i = 1)
    (u : V) (f : (V → R) → ℝ) :
    (∑ r, (∏ v, p v (r v)) * f r) =
    ∑ r, (∏ v, p v (r v)) * ∑ i, p u i * f (Function.update r u i) := by
  let swap : (V → R) × R → (V → R) × R :=
    fun (r,i) => (Function.update r u i, r u)
  have inv : ∀ x, swap (swap x) = x := by
    rintro ⟨r,i⟩
    simp [swap, Function.update_idem]
  let e : ((V → R) × R) ≃ ((V → R) × R) := ⟨swap,swap,inv,inv⟩
  let a : ((V → R) × R) → ℝ := fun (r,i) => (∏ v, p v (r v)) * (p u i * f r)
  let b : ((V → R) × R) → ℝ := fun (r,i) =>
    (∏ v, p v (r v)) * (p u i * f (Function.update r u i))
  have he : ∑ x, a x = ∑ x, b x := by
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨r,i⟩
    change _ = b (Function.update r u i, r u)
    simp only [a,b,Function.update_idem, Function.update_eq_self]
    rw [← Finset.mul_prod_erase _ (fun v => p v (r v)) (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ (fun v => p v (Function.update r u i v)) (Finset.mem_univ u)]
    have eq : ∏ v ∈ Finset.univ.erase u, p v (Function.update r u i v) =
        ∏ v ∈ Finset.univ.erase u, p v (r v) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      simp [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    rw [eq, Function.update_self]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [a, b, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul] at he
  exact he

namespace RankKit
variable [LinearOrder V] (D : RankKit R) {f h : (V → R) → ℝ}

omit [LinearOrder V] in
theorem prob_nn (r : V → R) : 0 ≤ D.prob r :=
  Finset.prod_nonneg fun _ _ => D.pnonneg _

theorem prob_sum : ∑ r : V → R, D.prob r = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : V) (i : R) => D.p i)]
  simp [D.norm]

theorem av_const (x : ℝ) : D.av (fun _ : V → R => x) = x := by
  unfold av
  rw [← Finset.sum_mul, D.prob_sum, one_mul]

theorem av_mono (e : ∀ r, f r ≤ h r) : D.av f ≤ D.av h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (D.prob_nn i)

theorem av_nonneg (e : ∀ r, 0 ≤ f r) : 0 ≤ D.av f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.prob_nn i) (e i)

theorem av_sum {I : Type} [Fintype I] (g : (V → R) → I → ℝ) :
    D.av (fun r => ∑ i, g r i) = ∑ i, D.av (fun r => g r i) := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_comm

theorem av_mul (x : ℝ) (g : (V → R) → ℝ) : D.av (fun r => x * g r) = x * D.av g := by
  simp only [av, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _

theorem av_mul' (g : (V → R) → ℝ) (x : ℝ) : D.av (fun r => g r * x) = D.av g * x := by
  simp only [av, Finset.sum_mul, mul_assoc]

theorem av_add (g l : (V → R) → ℝ) : D.av (fun r => g r + l r) = D.av g + D.av l := by
  simp only [av, mul_add, Finset.sum_add_distrib]

theorem av_sub (g l : (V → R) → ℝ) : D.av (fun r => g r - l r) = D.av g - D.av l := by
  simp only [av, mul_sub, Finset.sum_sub_distrib]

theorem av_resample (u : V) (g : (V → R) → ℝ) :
    D.av g = D.av (fun r => ∑ i, D.p i * g (Function.update r u i)) :=
  fresh_coordinate (fun _ => D.p) (fun _ => D.norm) u g

theorem av_coord (u : V) (g : R → ℝ) :
    D.av (fun r : V → R => g (r u)) = ∑ i, D.p i * g i := by
  rw [D.av_resample u]
  simp only [Function.update_self, D.av_const]

end RankKit
end Reuse
