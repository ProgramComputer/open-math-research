import Exchange

/-! Replace each selected old unit by an extra test. The replacement
is chosen before any of the other tests return their outcomes. -/
noncomputable section
namespace Turnpike

variable {p : ℝ} {m k t n : ℕ} {D : Jobs}

lemma swap_all (hp : Prob p) (hm : 2 < m) (t : ℕ)
    (hd : valid k D) (cut : k*(m-1) < n) (A B : Jobs) (r : ℕ)
    (part : A+B = D) (full : r+A.card = m) :
    batch p k m (fun T => best p m k t (n-m) (D+T)) ≤
    batch p k r (fun T => best p m k t (n-r) (serve A+B+T)) := by
  induction A using Multiset.induction_on generalizing B r with
  | empty =>
    simp only [Multiset.card_zero,Nat.add_zero] at full
    simp only [zero_add] at part
    simp only [full,part,serve_zero,zero_add,le_refl]
  | @cons j A ih =>
    rw [← Multiset.singleton_add,add_comm ({j} : Jobs) A] at part ⊢
    rw [Multiset.card_cons] at full
    have hv : j < k := hd j (by rw [← part]; simp)
    have hj := Nat.mul_le_mul_right (m-1) (show j+1 ≤ k from hv)
    have small : (j+1)*(m-1) ≤ k*(m-1) := hj
    rw [Nat.succ_mul] at small
    have enough : j*(m-1) ≤ n-(r+1) := by omega
    have eq : A+(B+{j}) = D := by rw [← part]; ac_rfl
    apply le_trans (ih (B+{j}) (r+1) eq (by omega))
    rw [last_test,serve_add,serve_one]
    apply batch_le hp
    intro T _
    rw [show serve A + (B+{j}) + T = serve A+B+T+{j} by ac_rfl,
        show serve A + mark j + B + T = serve A+B+T+mark j by ac_rfl,
        show n-r = n-(r+1)+1 by omega]
    exact advance hp hm k t _ j (serve A+B+T) enough

lemma cutoff (p : ℝ) (m k t n : ℕ) (D : Jobs) (hm : 2 < m) (hk : 0 < k)
    (hp : Prob p) (hd : valid k D) (cut : k*(m-1)+1 ≤ n) :
    best p m k (t+1) n D = 1 + batch p k m (fun T => best p m k t (n-m) (D+T)) := by
  have room : m ≤ n := by
    have := Nat.mul_le_mul_right (m-1) (show 1 ≤ k from hk)
    rw [Nat.one_mul] at this
    omega
  apply le_antisymm
  · have h := full_le (p := p) (k := k) (t := t) (by omega : 0 < m) room
      (zero_add D) (by simp)
    simpa only [serve_zero,zero_add] using h
  · obtain ⟨r,A,B,_,part,paid,eq⟩ := best_action p m k t n D (by omega)
    rw [min_eq_left (by omega)] at paid
    rw [eq]
    exact add_le_add_right (swap_all hp hm t hd cut A B r part paid) _

end Turnpike
