import FixedFluid
import FixedLoss

/-!
Sum the one-step inequalities over the conditional action distributions.
The rate can depend on the state if it never increases on a transition.
After the first step of LP-update the safe count vanishes.
-/
noncomputable section
namespace FixedArm
open State
set_option maxHeartbeats 1200000

private lemma weighted (l : List (Action × ℝ)) (f : Action → ℝ) (K : ℝ)
    (h : ∀ aw ∈ l, 0 ≤ aw.2 ∧ f aw.1 ≤ K) :
    (l.map fun aw => aw.2 * f aw.1).sum ≤ (l.map Prod.snd).sum * K := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hw, hx⟩ := h x List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hw)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

variable {b : ℕ} {π : Schedule}

private lemma one_more (hp : ∀ i, Feasible b (π i)) (i t : ℕ) (s : Config)
    (hs : s.length = 2*b) (k : ℝ)
    (h : ∀ aw ∈ π i s, aw.1.length = 2*b → pulls aw.1 ≤ (b : ℝ) →
      payment s aw.1 + joint s aw.1 (total π t (i+1)) ≤ k) :
    total π (t+1) i s ≤ k := by
  obtain ⟨hm,hf⟩ := hp i s hs
  have mix := weighted (π i s) (fun a => payment s a + joint s a (total π t (i+1))) k
    (fun aw hw => ⟨(hf aw hw).1,h aw hw (hf aw hw).2.1 (hf aw hw).2.2⟩)
  rw [hm,one_mul] at mix
  exact mix

lemma telescope (hp : ∀ i, Feasible b (π i)) (f r : Config → ℝ)
    (pos : ∀ s, 0 ≤ f s)
    (step : ∀ (s : Config) (a : Action), s.length = 2*b → a.length = 2*b →
      pulls a ≤ (b : ℝ) →
      (∀ y, Outcome s a y → r y ≤ r s) ∧
        payment s a + joint s a f ≤ r s + f s)
    (t i : ℕ) (s : Config) (hs : s.length = 2*b) :
    total π t i s ≤ t * r s + f s := by
  induction t generalizing s i with
  | zero => simpa [total] using pos s
  | succ t ih =>
    apply one_more hp i t s hs
    intro aw _ ha pc
    have len := hs.trans ha.symm
    obtain ⟨decr,dr⟩ := step s aw.1 hs ha pc
    have major (y : Config) (hy : Outcome s aw.1 y) :
        total π t (i+1) y ≤ t * r s + f y :=
      (ih (i+1) y (hy.length.trans hs)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (decr y hy) (Nat.cast_nonneg t)) _)
    have j := jmono major len
    rw [jadd, jconst len] at j
    rw [Nat.cast_succ]
    linarith only [j,dr]

private lemma eliminated (b : ℕ) : after safe1 (start b) (chosen b) = 0 := by
  have aux (m n : ℕ) : after safe1 (List.replicate m W ++ List.replicate n G)
        (List.replicate m true ++ List.replicate n false) = 0 := by
    induction m with
    | zero =>
      simp
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,after,next,safe1,ih]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, List.replicate_succ (a := true),
        List.cons_append, after, ih]
      simp [safe1,next]
  exact aux b b

lemma finite_global (hp : ∀ i, Feasible b (π i)) (s : Config)
    (hs : s.length = 2*b) :
    ∃ C : ℝ, ∀ t : ℕ, total π t 0 s ≤ 35/36 * t * s.length + C := by
  let p := (1/2:ℝ)^(2*b)
  have h : 0 < p := by unfold p; positivity
  refine ⟨U b p s, fun t => ?_⟩
  have hl (x : Config) : 0 ≤ U b p x :=
    div_nonneg (add_nonneg (V_nonneg b h x) (nonnegative_counts x).1) (by norm_num)
  have ht := telescope hp (U b p) (fun _ => 35/36 * (2*b:ℝ)) hl (by
    intro x a hx ha pc
    exact ⟨fun _ _ => le_rfl,
      global_drift h (by rw [hx]) (hx.trans ha.symm) hx pc⟩) t 0 s hs
  rw [hs, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [ht]

lemma finite_first (hb : 0 < b) {τ : ℕ}
    (hp : ∀ i, Feasible b (π i))
    (hf : ∀ aw ∈ π 0 (start b), First (start b) τ aw.1) :
    ∃ C : ℝ, ∀ t : ℕ, total π t 0 (start b) ≤ 3/4 * t * (start b).length + C := by
  let p := (1/2:ℝ)^(2*b)
  have h : 0 < p := by unfold p; positivity
  let r (s : Config) := 3*(b:ℝ)/2 + safe s
  have ht := telescope hp (V b p) r (V_nonneg b h) (by
    intro x a hx ha pc
    have len := hx.trans ha.symm
    refine ⟨?_, drift h (by rw [hx]) len pc⟩
    intro y hy
    unfold r
    rw [hy.counts.2]
    exact add_le_add_right (budgets len).1 _)
  refine ⟨safe (start b) + V b p (start b), ?_⟩
  intro t
  cases t with
  | zero =>
    simpa [total] using add_nonneg (nonnegative_counts (start b)).1 (V_nonneg b h (start b))
  | succ t =>
    apply one_more hp 0 t (start b) (start_length b)
    intro aw hw ha pc
    have eq := forced_action hb ha pc (hf aw hw)
    have len := (start_length b).trans ha.symm
    have major (y : Config) (hy : Outcome (start b) aw.1 y) :
        total π t (0+1) y ≤ t * (3*(b:ℝ)/2) + V b p y := by
      have bound := ht t 1 y (hy.length.trans (start_length b))
      unfold r at bound
      rw [hy.counts.2, eq, eliminated, add_zero] at bound
      exact bound
    have j := jmono major len
    rw [jadd, jconst len] at j
    have dr := drift h (by rw [start_length]) len pc
    rw [start_length, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    linarith only [j,dr]

lemma limit_upper {s : Config} (hs : 0 < s.length) {r g : ℝ}
    (bound : ∃ C : ℝ, ∀ t : ℕ, total π t 0 s ≤ r * t * s.length + C)
    (hg : Gain π s g) : g ≤ r := by
  obtain ⟨C,hC⟩ := bound
  by_contra! h
  let ε := (g-r)/2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  have hen : 0 < ε * s.length := mul_pos he (Nat.cast_pos.mpr hs)
  obtain ⟨T, hT⟩ := hg ε he
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (ε * s.length))
  let t := T + M + 1
  have ht : T ≤ t := Nat.le_succ_of_le (Nat.le_add_right T M)
  have hm : M ≤ t := Nat.le_succ_of_le (Nat.le_add_left M T)
  have small : C < t * (ε * s.length) :=
    (div_lt_iff₀ hen).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have lower := (abs_le.mp (hT t ht (Nat.succ_pos _))).1
  dsimp only [ε] at lower small
  linarith only [lower, small, hC t]

end FixedArm
