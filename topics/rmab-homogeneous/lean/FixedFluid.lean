import FixedModel

/-! The first finite-horizon decision and its integer implementation. -/
noncomputable section
namespace FixedArm
open State
set_option maxHeartbeats 1500000

def launch : Occ
  | W, true | G, false => 1/2
  | _, _ => 0

def steady : Occ
  | A, false | B, true => 1/2
  | _, _ => 0

def chosen (b : ℕ) : Action := List.replicate b true ++ List.replicate b false

lemma start_length (b : ℕ) : (start b).length = 2*b := by
  simp [start, two_mul]

lemma initial_mass (b : ℕ) (hb : 0 < b) : empirical (start b) = mass launch := by
  have h : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  funext i
  cases i <;> simp [empirical, count, start, List.count_replicate, mass, launch] <;>
    field_simp <;> ring

lemma steady_valid : validStep (evolve steady) steady := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i a; cases i <;> cases a <;> norm_num [steady]
  · norm_num [mass, steady, sum6]
  · funext i; cases i <;> norm_num [evolve, sum6, mass, steady, kernel, next]
  · norm_num [active, sum6, steady]

lemma launch_valid : validStep (mass launch) launch := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · intro i a; cases i <;> cases a <;> norm_num [launch]
  · norm_num [mass, launch, sum6]
  · norm_num [active, sum6, launch]

lemma launched : evolve launch = evolve steady := by
  funext i
  cases i <;> norm_num [evolve, sum6, launch, steady, kernel, next]

lemma pay_steady : pay steady = 1 := by norm_num [pay, sum6, steady, reward]
lemma pay_launch : pay launch = 1 := by norm_num [pay, sum6, launch, reward]

lemma pay_loss (z : Occ) (h : normalized z) :
    pay z + (z W false + z G true)/8 ≤ 1 := by
  obtain ⟨pos, eq⟩ := h
  simp only [pay, sum6, reward, mass] at eq ⊢
  linarith only [eq, pos A true, pos B false, pos D false, pos H false]

theorem relaxation_ok : Relaxation := by
  refine ⟨⟨steady, steady_valid, pay_steady⟩, fun z hz => ?_, ?_⟩
  · linarith only [pay_loss z hz, hz.1 W false, hz.1 G true]
  · intro i; cases i <;> norm_num [reward]

lemma plan_bound {v : List Occ} {x : Dist} (h : Plan x v) :
    value v ≤ (v.length : ℝ) := by
  induction v generalizing x with
  | nil => simp [value]
  | cons z zs ih =>
    change validStep x z ∧ Plan (evolve z) zs at h
    have tail := ih h.2
    have head := relaxation_ok.2.1 z h.1.1
    simp only [value, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at tail ⊢
    linarith

lemma stay (n : ℕ) : Plan (evolve steady) (List.replicate n steady) ∧
    value (List.replicate n steady) = n := by
  induction n with
  | zero => simp [Plan, value]
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨⟨steady_valid, ih.1⟩, ?_⟩
    change pay steady + value (List.replicate n steady) = _
    rw [pay_steady, ih.2, Nat.cast_succ, add_comm]

lemma best (n : ℕ) : Optimal (mass launch) (launch :: List.replicate n steady) ∧
    value (launch :: List.replicate n steady) = n + (1:ℝ) := by
  have eq : value (launch :: List.replicate n steady) = n + (1:ℝ) := by
    change pay launch + value (List.replicate n steady) = _
    rw [pay_launch, (stay n).2, add_comm]
  refine ⟨⟨⟨launch_valid, ?_⟩, ?_⟩, eq⟩
  · rw [launched]; exact (stay n).1
  · intro v hv hl
    have h := plan_bound hv
    rw [hl, List.length_cons, List.length_replicate, Nat.cast_succ] at h
    exact h.trans_eq eq.symm

lemma forced {z : Occ} {zs : List Occ} (h : Optimal (mass launch) (z :: zs)) :
    z W true = 1/2 ∧ z G true = 0 := by
  have lower := h.2 _ (best zs.length).1.1 (by simp)
  rw [(best zs.length).2] at lower
  change _ ≤ pay z + value zs at lower
  have hp : validStep (mass launch) z ∧ Plan (evolve z) zs := h.1
  have hw := congrFun hp.1.2.1 W
  simp only [mass,launch] at hw
  constructor <;> linarith only [hw, lower, pay_loss z hp.1.1, plan_bound hp.2,
    hp.1.1.1 W false, hp.1.1.1 G true]

private lemma assign_nat (s : Config) (a : Action) (i : State) :
    ∃ n : ℕ, assigned s a i = n := by
  induction s generalizing a with
  | nil => exact ⟨0, by simp [assigned]⟩
  | cons x xs ih =>
    cases a with
    | nil => exact ⟨0, by simp [assigned]⟩
    | cons y ys =>
      obtain ⟨n, hn⟩ := ih ys
      by_cases h : x = i ∧ y = true
      · exact ⟨n+1, by simp [assigned, h, hn, add_comm]⟩
      · exact ⟨n, by simp [assigned, h, hn]⟩

private lemma assign_le (s : Config) (a : Action) :
    assigned s a W ≤ count s W := by
  induction s generalizing a with
  | nil => simp [assigned,count]
  | cons x xs ih =>
    cases a with
    | nil => simp [assigned,count]
    | cons y ys =>
      have h := ih ys
      unfold count at h
      cases x <;> cases y <;> simp [assigned, count] <;> linarith

private lemma no_pulls (a : Action) (h : pulls a ≤ 0) :
    a = List.replicate a.length false := by
  have nonneg (t : Action) : 0 ≤ pulls t := by
    induction t with
    | nil => exact le_rfl
    | cons u us ih => cases u <;> simp [pulls] <;> linarith
  induction a with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | false =>
      simp only [pulls, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]
    | true =>
      simp [pulls] at h
      linarith [nonneg ys]

private lemma force_prefix (m b : ℕ) (a : Action)
    (len : a.length = m+b) (pc : pulls a ≤ (m : ℝ))
    (hw : assigned (List.replicate m W ++ List.replicate b G) a W = m) :
    a = List.replicate m true ++ List.replicate b false := by
  induction m generalizing a with
  | zero =>
    simp at pc len
    simpa [len] using no_pulls a pc
  | succ m ih =>
    cases a with
    | nil => simp at len; omega
    | cons y ys =>
      rw [List.replicate_succ, List.cons_append, assigned, Nat.cast_succ] at hw
      have h := assign_le (List.replicate m W ++ List.replicate b G) ys
      simp [count, List.count_replicate] at h
      cases y with
      | false => simp at hw; linarith
      | true =>
        simp [pulls] at pc
        simp at hw
        rw [List.replicate_succ, List.cons_append]
        exact congrArg (List.cons true) (ih ys (by simp at len; omega)
          (by linarith) (by linarith))

theorem forced_action {b τ : ℕ} (hb : 0 < b) {a : Action}
    (ha : a.length = 2*b) (pc : pulls a ≤ (b : ℝ)) (f : First (start b) τ a) :
    a = chosen b := by
  obtain ⟨z,zs,_,ho,v,hv,he,hr⟩ := f
  rw [initial_mass b hb] at ho
  have hw := (forced ho).1
  have hplan : validStep (mass launch) z ∧ Plan (evolve z) zs := ho.1
  rw [min_eq_left hplan.1.2.2] at he
  unfold active sum6 at he
  have hw' : v W = 1/2 := by
    linarith only [he, hw, hv A, hv B, hv D, hv W, hv G, hv H]
  obtain ⟨n,hn⟩ := assign_nat (start b) a W
  have h := hr W
  rw [hn, hw', start_length, Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨l,u⟩ := abs_lt.mp h
  have h1 : b < n+1 := by exact_mod_cast (show (b:ℝ) < n+1 by linarith)
  have h2 : n < b+1 := by exact_mod_cast (show (n:ℝ) < b+1 by linarith)
  have heq : n = b := by omega
  subst n
  exact force_prefix b b a (by omega) pc hn

private lemma assigned_chosen (b : ℕ) (i : State) :
    assigned (start b) (chosen b) i = if W = i then (b:ℝ) else 0 := by
  have aux (m n : ℕ) :
      assigned (List.replicate m W ++ List.replicate n G)
        (List.replicate m true ++ List.replicate n false) i =
          if W = i then (m:ℝ) else 0 := by
    induction m with
    | zero =>
      simp
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,assigned,ih]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, List.replicate_succ (a := true),
        List.cons_append, assigned, ih]
      by_cases he : W = i <;> simp [he,add_comm]
  exact aux b b

theorem first_exists (b τ : ℕ) (hb : 0 < b) (hτ : 0 < τ) :
    ∃ a : Action, a.length = 2*b ∧ pulls a ≤ (b : ℝ) ∧ First (start b) τ a := by
  have hp (m n : ℕ) : pulls (List.replicate m true ++ List.replicate n false) = m := by
    induction m with
    | zero =>
      simp
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,pulls,ih]
    | succ m ih => rw [List.replicate_succ, List.cons_append, pulls, ih]; simp [add_comm]
  cases τ with
  | zero => omega
  | succ n =>
    refine ⟨chosen b, by simp [chosen, two_mul], (hp b b).le, launch,
      List.replicate n steady, by simp, ?_, (fun i => launch i true), fun i => le_rfl, ?_, ?_⟩
    · rw [initial_mass b hb]; exact (best n).1
    · exact (min_eq_left launch_valid.2.2).symm
    · intro i
      rw [assigned_chosen, start_length]
      cases i <;> norm_num [launch]
      ring_nf
      norm_num

end FixedArm
