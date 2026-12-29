import Underload

/-! Compare a state to the same state with one fewer untested job,
an observed random tail, and one extra unit of known work. -/
noncomputable section
namespace Turnpike

def trial (p : ℝ) (k : ℕ) (V : Value) (n : ℕ) (D : Jobs) : ℝ :=
  p * V n D + (1-p) * V n (D + mark k)

variable {p : ℝ} {m k t n r j : ℕ} {R D A B : Jobs}

lemma last_test (p : ℝ) (k : ℕ) (V : Value) (n r : ℕ) (D : Jobs) :
    batch p k (r+1) (fun T => V n (D+T)) =
      batch p k r (fun T => trial p k V n (D+T)) := by
  simp only [batch,trial,add_assoc]
  exact (batch_pair p p (1-p) k r (fun T => V n (D+T))
    (fun T => V n (D+(T+mark k)))).symm

lemma full_le (hm : 0 < m) (hr : r ≤ n) (part : A+B = D) (busy : r+A.card = m) :
    best p m k (t+1) n D ≤
      1 + batch p k r (fun T => best p m k t (n-r) (serve A+B+T)) := by
  have room : m ≤ n+D.card := by rw [← part,Multiset.card_add]; omega
  exact best_le (a := ⟨r,A,B⟩) (by omega)
    ⟨hr,part,busy.trans (min_eq_left room).symm⟩

lemma trial_le (hp : Prob p) (hm : 0 < m)
    (hr : r ≤ n) (part : A+B = D) (busy : r+A.card = m) :
    trial p k (best p m k (t+1)) n D ≤
      1 + batch p k r (fun T => trial p k (best p m k t) (n-r) (serve A+B+T)) := by
  have e : A+(B+mark k) = D+mark k := by rw [← add_assoc,part]
  have u := full_le (p := p) (k := k) (t := t) hm hr part busy
  have v := full_le (p := p) (k := k) (t := t) hm hr e busy
  have f : ∀ T, serve A+(B+mark k)+T = serve A+B+T+mark k := fun T => by ac_rfl
  simp only [f] at v
  unfold trial
  rw [batch_pair]
  linarith only [mul_le_mul_of_nonneg_left u hp.1,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hp.2)]

lemma locate (part : A+B = R+mark j) :
    (∃ C, A+C = R ∧ B = C+mark j) ∨
    (∃ l C, j = l+1 ∧ C+B = R ∧ A = C+{l}) := by
  cases j with
  | zero => exact Or.inl ⟨B,by simpa [mark] using part,by simp [mark]⟩
  | succ l =>
    rw [mark] at part
    have mem : l ∈ A+B := by rw [part]; simp
    rcases Multiset.mem_add.mp mem with h|h
    · obtain ⟨C,e⟩ := Multiset.exists_cons_of_mem h
      rw [← Multiset.singleton_add,add_comm] at e
      refine Or.inr ⟨l,C,rfl,?_,e⟩
      rw [e,add_right_comm] at part
      exact add_right_cancel part
    · obtain ⟨C,e⟩ := Multiset.exists_cons_of_mem h
      rw [← Multiset.singleton_add,add_comm] at e
      rw [e,← add_assoc] at part
      exact Or.inl ⟨C,add_right_cancel part,e⟩

/-- n is the number still fresh on the left. The right side has n+1.
The initial test outcome is averaged outside the optimized left value. -/
lemma advance (hp : Prob p) (hm : 2 < m) (k t n j : ℕ) (R : Jobs)
    (many : j*(m-1) ≤ n) :
    trial p k (best p m k t) n (R+{j}) ≤ best p m k t (n+1) (R+mark j) := by
  induction t generalizing n j R with
  | zero => simp [trial,best]
  | succ t ih =>
    have mp : 0 < m := by omega
    by_cases room : n+1+(R+mark j).card < m
    · cases j with
      | zero =>
        simp only [mark,add_zero] at room ⊢
        exact idle hp k t n R room
      | succ j =>
        rw [Nat.succ_mul] at many
        omega
    obtain ⟨r,A,B,le,part,paid,eq⟩ :=
      best_action p m k t (n+1) (R+mark j) (by omega)
    rw [min_eq_left (by omega)] at paid
    rw [eq]
    rcases locate part with ⟨C,hc,hb⟩ | ⟨l,C,ej,hc,ha⟩
    · subst B
      cases r with
      | zero =>
        have h : A + (C+{j}) = R+{j} := by rw [← add_assoc,hc]
        apply le_trans (trial_le hp mp (Nat.zero_le n) h paid)
        simp only [Nat.sub_zero,batch,add_zero,← add_assoc]
        exact add_le_add_right (ih n j (serve A+C) many) _
      | succ r =>
        have h : (A+{j}) + C = R+{j} := by rw [add_right_comm,hc]
        have busy : r + (A+({j} : Jobs)).card = m := by
          rw [Multiset.card_add,Multiset.card_singleton]
          omega
        apply le_trans (trial_le hp mp (Nat.le_of_succ_le_succ le) h busy)
        rw [last_test,Nat.succ_sub_succ,serve_add,serve_one,← add_assoc (serve A) C (mark j),
          add_right_comm (serve A) (mark j) C]
    · subst j A
      rw [Nat.succ_mul] at many
      rw [Multiset.card_add,Multiset.card_singleton] at paid
      have h : C+({l+1} : Jobs)+B = R+{l+1} := by rw [add_right_comm,hc]
      have busy : r+(C+({l+1} : Jobs)).card = m := by
        rw [Multiset.card_add,Multiset.card_singleton]
        omega
      have rn : r ≤ n := by omega
      apply le_trans (trial_le hp mp rn h busy)
      apply add_le_add_right
      apply batch_le hp
      intro T _
      rw [serve_add,serve_one,mark,serve_add C {l},serve_one,
        Nat.succ_sub rn]
      have u := ih (n-r) l (serve C+B+T) (by omega)
      rw [show serve C + {l} + B + T = serve C+B+T+{l} from by ac_rfl,
        show serve C + mark l + B + T = serve C+B+T+mark l from by ac_rfl]
      exact u

end Turnpike
