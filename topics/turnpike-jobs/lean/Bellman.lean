import Expectation
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Dedup

noncomputable section
namespace Turnpike
open Classical

variable {p : ℝ} {m n k t : ℕ} {D : Jobs} {a : Action} {V : Value}

lemma split_card (D : Jobs) (r : ℕ) (hr : r ≤ D.card) :
    ∃ A B : Jobs, A+B = D ∧ A.card = r := by
  induction D using Multiset.induction_on generalizing r with
  | empty => simp at hr; exact ⟨0,0,by simp,by simp [hr]⟩
  | @cons j D ih =>
    cases r with
    | zero => exact ⟨0,_,zero_add _,rfl⟩
    | succ r =>
      rw [Multiset.card_cons] at hr
      obtain ⟨A,B,e,h⟩ := ih r (by omega)
      exact ⟨j ::ₘ A,B,by rw [Multiset.cons_add,e],by rw [Multiset.card_cons,h]⟩

lemma exists_action (m n : ℕ) (D : Jobs) : ∃ a, Legal m n D a := by
  obtain ⟨A,B,e,h⟩ := split_card D (min m (n+D.card) - min m n) (by omega)
  exact ⟨⟨min m n,A,B⟩,min_le_right _ _,e,
    show min m n + A.card = min m (n+D.card) by omega⟩

def actions (m n : ℕ) (D : Jobs) : Finset Action :=
  let subsets := D.powerset.toFinset
  (((Finset.range (n+1)).product (subsets.product subsets)).image
    (fun x => Action.mk x.1 x.2.1 x.2.2)).filter (Legal m n D)

lemma legal_mem : a ∈ actions m n D ↔ Legal m n D a := by
  unfold actions
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨hr,e,_⟩ := h
  refine Finset.mem_image.mpr ⟨(a.tests,a.working,a.waiting),?_,rfl⟩
  have hw : a.working ≤ D := by rw [← e]; exact Multiset.le_add_right _ _
  have hb : a.waiting ≤ D := by rw [← e]; exact Multiset.le_add_left _ _
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
    Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hw),
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hb)⟩⟩

lemma minimize (p : ℝ) (m k : ℕ) (V : Value) (n : ℕ) (D : Jobs) :
    ∃ a, Legal m n D a ∧ ∀ b, Legal m n D b → after p k V n a ≤ after p k V n b := by
  obtain ⟨a,h⟩ := exists_action m n D
  obtain ⟨b,hb,low⟩ := Finset.exists_min_image (actions m n D) (after p k V n)
    ⟨a,legal_mem.mpr h⟩
  exact ⟨b,legal_mem.mp hb,fun b' hb' => low b' (legal_mem.mpr hb')⟩

def pick (p : ℝ) (m k : ℕ) (V : Value) (n : ℕ) (D : Jobs) :=
  (minimize p m k V n D).choose

def best (p : ℝ) (m k : ℕ) : ℕ → Value
  | 0 => fun _ _ => 0
  | t+1 => fun n D => if n + D.card = 0 then 0 else
      1 + after p k (best p m k t) n (pick p m k (best p m k t) n D)

lemma best_step (busy : 0 < n+D.card) :
    best p m k (t+1) n D =
    1 + after p k (best p m k t) n (pick p m k (best p m k t) n D) := by
  simp only [best,ite_eq_right busy.ne']

lemma best_le (busy : 0 < n+D.card) (ha : Legal m n D a) :
    best p m k (t+1) n D ≤ 1 + after p k (best p m k t) n a := by
  rw [best_step busy]
  exact add_le_add_right ((minimize _ _ _ _ _ _).choose_spec.2 a ha) _

lemma pick_legal (p : ℝ) (m k : ℕ) (V : Value) (n : ℕ) (D : Jobs) :
    Legal m n D (pick p m k V n D) := (minimize _ _ _ _ _ _).choose_spec.1

lemma best_action (p : ℝ) (m k t n : ℕ) (D : Jobs) (busy : 0 < n + D.card) :
    ∃ r A B, r ≤ n ∧ A+B = D ∧ r+A.card = min m (n+D.card) ∧
      best p m k (t+1) n D = 1 + batch p k r
        (fun T => best p m k t (n-r) (serve A + B + T)) := by
  let a := pick p m k (best p m k t) n D
  have h : Legal m n D a := pick_legal _ _ _ _ _ _
  exact ⟨a.tests,a.working,a.waiting,h.1,h.2.1,h.2.2,best_step busy⟩

lemma best_zero (p : ℝ) (m k t : ℕ) : best p m k t 0 0 = 0 := by
  cases t <;> simp [best]

end Turnpike
