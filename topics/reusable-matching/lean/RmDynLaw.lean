import RmDynModel
import RmAv

noncomputable section
namespace Reuse
open scoped Classical
namespace Law
variable {S I : Type} [Fintype S] [Fintype I] (L : Law S)

theorem avg_const (x : ℝ) : L.avg (fun _ => x) = x := by
  unfold avg
  rw [← Finset.sum_mul, L.norm, one_mul]

theorem avg_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : L.avg f ≤ L.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (L.nn i)

theorem avg_nn {f : S → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ L.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (L.nn i) (h i)

theorem avg_sum (f : S → I → ℝ) :
    L.avg (fun s => ∑ i, f s i) = ∑ i, L.avg (fun s => f s i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_mul (x : ℝ) (f : S → ℝ) :
    L.avg (fun s => x * f s) = x * L.avg f := by
  simp only [avg, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _

theorem avg_mul' (f : S → ℝ) (x : ℝ) : L.avg (fun s => f s * x) = L.avg f * x := by
  simp only [avg, Finset.sum_mul, mul_assoc]

theorem avg_add (f g : S → ℝ) :
    L.avg (fun s => f s + g s) = L.avg f + L.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : S → ℝ) :
    L.avg (fun s => f s - g s) = L.avg f - L.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_resample [DecidableEq I] (p : I → Law S) (i : I) (f : (I → S) → ℝ) :
    (product p).avg f =
    (product p).avg (fun x => (p i).avg (fun d => f (Function.update x i d))) :=
  fresh_coordinate (fun j => (p j).p) (fun j => (p j).norm) i f

theorem avg_fresh [DecidableEq I] (p : I → Law S) (i : I) (f : (I → S) → ℝ)
    (g : S → ℝ) (h : ∀ x d, f (Function.update x i d) = f x) :
    (product p).avg (fun x => f x * g (x i)) = (product p).avg f * (p i).avg g := by
  rw [avg_resample p i]
  simp only [Function.update_self, h, avg_mul, avg_mul']

end Law

def atom (A : Prop) : ℝ := if A then 1 else 0

theorem atom_nn (A : Prop) : 0 ≤ atom A := by unfold atom; split <;> norm_num
theorem atom_le (A : Prop) : atom A ≤ 1 := by unfold atom; split <;> norm_num

theorem atom_sum {S : Type} [Fintype S] (f : S → Prop)
    (h : ∀ a b, f a → f b → a = b) :
    (∑ i, atom (f i)) = atom (∃ i, f i) := by
  by_cases ex : ∃ i, f i
  · rw [atom, ite_eq_left ex]
    obtain ⟨i,hi⟩ := ex
    rw [Finset.sum_eq_single i]
    · simp [atom,hi]
    · intro j _ ne
      simp [atom,show ¬ f j from fun hj => ne (h j i hj hi)]
    · simp
  · rw [show atom (∃ i, f i) = 0 from ite_eq_right ex]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi => ex ⟨i,hi⟩)

namespace Instance
variable {V : Type} {n : ℕ} [Fintype V] [LinearOrder V] (I : Instance V n)

theorem expected_reward (P : Assign V n) :
    I.table.avg (I.payoff P) = reward I.c (I.marginal P) := by
  unfold payoff
  simp only [reward, marginal, Law.avg_sum, Law.avg_mul]

theorem marginal_nn (P : Assign V n) (v : V) (t : Fin n) : 0 ≤ I.marginal P v t :=
  I.table.avg_nn (fun _ => atom_nn _)

theorem marginal_sum (P : Assign V n) (hp : I.Valid P) (t : Fin n) :
    ∑ v, I.marginal P v t ≤ 1 := by
  change ∑ v, I.table.avg (fun ω => atom (P ω v t)) ≤ 1
  rw [← Law.avg_sum, ← I.table.avg_const 1]
  refine I.table.avg_mono fun ω => ?_
  rw [atom_sum _ (fun a b => hp.one ω a b t)]
  exact atom_le _

theorem marginal_zero (P : Assign V n) (hp : I.Valid P) (v : V) (t : Fin n)
    (h : ¬ I.compatible v t) : I.marginal P v t = 0 := by
  have g (ω : Table V n) : ¬ P ω v t := fun a => h (hp.comp ω v t a)
  simp only [marginal, g, ite_false, Law.avg_const]

def localMarg (P : Assign V n) (v : V) (ω : Table V n) (t : Fin n) : ℝ :=
  (I.row v).avg (fun x => atom (P (Function.update ω v x) v t))

theorem marginal_local (P : Assign V n) (v : V) (t : Fin n) :
    I.marginal P v t = I.table.avg (fun ω => I.localMarg P v ω t) :=
  Law.avg_resample I.row v (fun ω => atom (P ω v t))

end Instance
end Reuse
