import Corner
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Prod

open scoped BigOperators

namespace Semaev
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem map_pow (L : V →ₗ[K] W) (op : Bi V → Bi V) (op' : Bi W → Bi W)
    (hop : ∀ g x t, L (op g x t) = op' (fun u v => L (g u v)) x t)
    (d : ℕ) (g : Bi V) (x t : ℕ) :
    L (timesPow op d g x t) = timesPow op' d (fun u v => L (g u v)) x t := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih => simp only [timesPow, ih, hop]

theorem map_lucas (L : V →ₗ[K] W) (a : K) (d : ℕ) (g : Bi V) :
    L (lucas a d g) = lucas a d (fun u v => L (g u v)) := by
  induction d using Nat.twoStepInduction generalizing g with
  | zero => exact map_zero L
  | one => rfl
  | more d ih ih' =>
    rw [lucas, map_add, ih', ih, lucas]
    congr 2
    funext u v
    simp only [timesA, timesC, map_add, map_smul]

theorem map_quad (L : V →ₗ[K] W) (a : K) (D i j : ℕ) (g : Bi V) :
    L (quad a D i j g) = quad a D i j (fun u v => L (g u v)) := by
  have ha := map_pow L timesA timesA (fun g x t => map_add L _ _)
  have hc := map_pow L (timesC a) (timesC a) (by intros; simp only [timesC, map_add, map_smul])
  unfold quad
  split
  · dsimp only
    split <;> simp only [map_lucas, ha, hc]
  · exact map_zero L

theorem map_fold (L : V →ₗ[K] W) (a : K) (m : ℕ) (F : Test m V) :
    L (fold a m F) = fold a m (fun e i => L (F e i)) := by
  induction m with
  | zero => exact map_zero L
  | succ m ih =>
    cases m with
    | zero => exact map_add L _ _
    | succ m =>
      simp only [fold, ih, map_quad, pair]
      rfl

theorem fold_zero (a : K) (m : ℕ) : fold a m (fun _ _ => (0 : V)) = 0 := by
  simpa using (map_fold (0 : V →ₗ[K] V) a m (fun _ _ => 0)).symm

theorem fold_add (a : K) (m : ℕ) (F G : Test m V) :
    fold a m (fun e i => F e i + G e i) = fold a m F + fold a m G := by
  let P : Test m (V × V) := fun e i => (F e i, G e i)
  have h := map_fold (LinearMap.fst K V V + LinearMap.snd K V V) a m P
  rw [LinearMap.add_apply, map_fold (LinearMap.fst K V V), map_fold (LinearMap.snd K V V)] at h
  exact h.symm

theorem fold_smul (a : K) (m : ℕ) (r : K) (F : Test m V) :
    fold a m (fun e i => r • F e i) = r • fold a m F := by
  exact (map_fold (r • (LinearMap.id : V →ₗ[K] V)) a m F).symm

theorem fold_finset_sum {ι : Type*} (a : K) (m : ℕ) (S : Finset ι) (F : ι → Test m V) :
    fold a m (fun e i => ∑ x ∈ S, F x e i) = ∑ x ∈ S, fold a m (F x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fold_zero (V := V) a m
  | insert x S hx ih => simp only [Finset.sum_insert hx, fold_add, ih]

/-- Two tests which agree inside the individual degree bounds have equal folds. -/
theorem fold_ext (a : K) (m : ℕ) {F G : Test m V}
    (h : ∀ e j, (∀ b, e b ≤ 2^(m-1)) → j ≤ 2^(m-1) → F e j = G e j) :
    fold a m F = fold a m G := by
  cases m with
  | zero => rfl
  | succ m =>
    let sub : V × V →ₗ[K] V := LinearMap.fst K V V - LinearMap.snd K V V
    let P : Test (m+1) (V × V) := fun e j => (F e j,G e j)
    have z : fold a (m+1) (fun e j => sub (P e j)) = 0 := by
      rw [fold_corner a _ (by omega)]
      · simp only [sub, P, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          h _ 0 (fun _ => le_rfl) (Nat.zero_le _), h _ 1 (fun _ => Nat.sub_le _ _) (Nat.one_le_pow _ _ (by decide)),
          sub_self, add_zero]
      · intro e j he hj
        exact sub_eq_zero.mpr (h e j he.1 hj)
    rw [← map_fold] at z
    change LinearMap.fst K V V (fold a (m+1) P) - LinearMap.snd K V V (fold a (m+1) P) = 0 at z
    rw [map_fold, map_fold] at z
    exact sub_eq_zero.mp z
end Semaev
