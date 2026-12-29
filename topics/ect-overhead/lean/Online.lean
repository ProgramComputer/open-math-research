import Period

namespace ECT
noncomputable section
open Kind
variable {n i l : ℕ} {s : Plan} {j : Kind} {v : Slot}

def epoch (n i : ℕ) : ℝ := i * (126*(n:ℝ)-3)

def reference (n : ℕ) : Plan := fun i j =>
  ⟨first n (epoch n i) j, Finset.range (wanted n j)⟩

lemma step (n i : ℕ) : epoch n (i+1) = last n (epoch n i) C := by
  simp only [epoch, last, Nat.cast_add, Nat.cast_one]
  ring

lemma nr (hn : 0 < n) : (1:ℝ) ≤ n := by exact_mod_cast hn

lemma epoch_mono (hn : 0 < n) {a b : ℕ} (h : a ≤ b) :
    epoch n a ≤ epoch n b := by
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast h
  linarith [nr hn]

lemma full (hn : 0 < n) (i : ℕ) (j : Kind) :
    Exact n (epoch n i) j (reference n i j) := by
  have hp : 0 < wanted n j := by cases j <;> simp only [wanted] <;> omega
  have hb : wanted n j ≤ 25*n := by cases j <;> simp only [wanted] <;> omega
  have hw : (reference n i j).width = wanted n j := by
    simp [reference, Slot.width]
  refine ⟨⟨?_, ?_, Finset.range_mono hb⟩, rfl, hw, ?_⟩
  · change 0 ≤ first n (epoch n i) j
    have h0 : 0 ≤ epoch n i := by
      have := epoch_mono hn (Nat.zero_le i)
      simpa [epoch] using this
    cases j <;> simp only [first] <;> linarith [nr hn]
  · exact ⟨0, Finset.mem_range.mpr hp⟩
  · rw [Slot.finish, hw, load_eq, last_eq, sq, mul_div_cancel_right₀ _ (by positivity)]
    simp only [reference]
    ring

def Done (n : ℕ) (s : Plan) (i : ℕ) : Prop :=
  ∀ h < i, ∀ k, Exact n (epoch n h) k (s h k)

def Prev (n : ℕ) (s : Plan) (i : ℕ) (j : Kind) : Prop :=
  (j ≠ A → Exact n (epoch n i) A (s i A)) ∧
  (j = C → Exact n (epoch n i) B (s i B))

lemma lowerStart (hn : 0 < n) (hs : Done n s i) (hv : v.valid n)
    (ho : ∀ h < i, ∀ k, Apart n k (s h k) j v) :
    epoch n i ≤ v.start := by
  induction i with
  | zero => simpa [epoch] using hv.1
  | succ i ih =>
    have ht := ih (fun h hh => hs h (Nat.lt_succ_of_lt hh))
      (fun h hh => ho h (Nat.lt_succ_of_lt hh))
    have e := hs i (Nat.lt_succ_self i)
    have u := ho i (Nat.lt_succ_self i)
    rw [step]
    exact barrier hn (e A) (e B) (e C) hv ht (u A) (u B) (u C)

lemma forced (hn : 0 < n) (hs : Done n s i) (hp : Prev n s i j)
    (hv : Fits n s i j v) (hf : v.finish n j ≤ last n (epoch n i) j) :
    Exact n (epoch n i) j v := by
  obtain ⟨ok,old,u,w⟩ := hv
  have ht := lowerStart hn hs ok old
  apply onTime ok _ hf
  cases j with
  | A => exact ht
  | B => exact afterA hn (hp.1 (by intro e; cases e)) ok ht (u (by intro e; cases e)) hf
  | C =>
    exact afterB hn (hp.2 rfl) ok
      (afterA hn (hp.1 (by intro e; cases e)) ok ht (u (by intro e; cases e)) hf) (w rfl) hf

lemma ends (hn : 0 < n) (i : ℕ) (k : Kind) :
    last n (epoch n i) k ≤ epoch n (i+1) := by
  rw [step]
  cases k <;> simp only [last] <;> linarith [nr hn]

lemma trial (hn : 0 < n) (hs : Done n s i) (hp : Prev n s i j) :
    Fits n s i j (reference n i j) := by
  have e := full hn i j
  refine ⟨e.valid, ?_, ?_, ?_⟩
  · intro h hh k
    left
    rw [(hs h hh k).finish, e.start]
    refine (ends hn h k).trans ((epoch_mono hn hh).trans ?_)
    cases j <;> simp only [first] <;> linarith [nr hn]
  · intro h
    left
    rw [(hp.1 h).finish, e.start]
    cases j <;> simp_all only [ne_eq, not_true_eq_false, first, last] <;> linarith [nr hn]
  · intro h
    left
    rw [(hp.2 h).finish, e.start, h]
    exact le_rfl

theorem realised (hn : 0 < n) (l : ℕ) : Greedy n l (reference n) := by
  have h i : Done n (reference n) i := fun t _ => full hn t
  have p i j : Prev n (reference n) i j :=
    ⟨fun _ => full hn i A,fun _ => full hn i B⟩
  refine ⟨fun i _ j => trial hn (h i) (p i j), ?_⟩
  intro i _ j u hu
  rw [(full hn i j).finish]
  by_contra! ht
  exact ht.ne (forced hn (h i) (p i j) hu ht.le).finish

lemma greedyDone (hn : 0 < n) (hg : Greedy n l s) : Done n s l := by
  suffices ∀ k ≤ l, Done n s k from this l le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ i ih =>
    intro hi
    have old := ih (Nat.le_of_succ_le hi)
    have next (j : Kind) (hp : Prev n s i j) : Exact n (epoch n i) j (s i j) := by
      apply forced hn old hp (hg.1 i hi j)
      rw [← (full hn i j).finish]
      exact hg.2 i hi j _ (trial hn old hp)
    have ha := next A ⟨fun e => (e rfl).elim,fun e => by contradiction⟩
    have hb := next B ⟨fun _ => ha,fun e => by contradiction⟩
    have hc := next C ⟨fun _ => ha,fun _ => hb⟩
    intro r hr j
    by_cases e : r = i
    · subst r
      cases j
      · exact ha
      · exact hb
      · exact hc
    exact old r (by omega) j

theorem runtime (hn : 0 < n) (hl : 0 < l) (hg : Greedy n l s) :
    Makespan n l s (epoch n l) := by
  have h := greedyDone hn hg
  constructor
  · intro i hi j
    rw [(h i hi j).finish]
    exact (ends hn i j).trans (epoch_mono hn hi)
  · have hi : l - 1 < l := by omega
    refine ⟨l-1, hi, C, ?_⟩
    rw [(h _ hi C).finish, ← step, Nat.sub_add_cancel hl]

end
end ECT
