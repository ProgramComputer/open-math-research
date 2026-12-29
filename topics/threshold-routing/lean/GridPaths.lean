import Box

/-! A sign comparison in a finite rectangle. We count directed crossings
of horizontal rays to prove the required separation of paths. -/

noncomputable section
namespace Routing

def GridAdj (i j k m : ℕ) : Prop :=
  (i + 1 = k ∧ j = m) ∨ (k + 1 = i ∧ j = m) ∨
  (i = k ∧ j + 1 = m) ∨ (i = k ∧ m + 1 = j)

namespace Separation

abbrev EdgeFn := ℕ → ℕ → ℕ → ℕ → ℤ
abbrev SumFn := EdgeFn → ℤ

/-- The last argument evaluates a sum over the directed steps. -/
inductive Walk (P : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → ℕ → SumFn → Prop where
  | here {i j} (h : P i j) : Walk P i j i j (fun _ => 0)
  | step {i j k m u v F} (h : P i j) (adj : GridAdj i j k m)
      (tail : Walk P k m u v F) :
      Walk P i j u v (fun f => f i j k m + F f)

variable {P : ℕ → ℕ → Prop} {i j k m u v a b : ℕ} {F : SumFn}

theorem Walk.start (w : Walk P i j k m F) : P i j := by
  cases w with
  | here h => exact h
  | step h _ _ => exact h

/-- Telescoping on a walk with a potential function. -/
theorem Walk.telescope (w : Walk P i j k m F) (f g : EdgeFn) (z : ℕ → ℕ → ℤ)
    (step : ∀ p q r s, P p q → P r s → GridAdj p q r s →
      f p q r s - g p q r s = z r s - z p q) :
    F f - F g = z k m - z i j := by
  induction w with
  | here _ => simp
  | @step i j k m u v F h e tail ih =>
    have eq := step _ _ _ _ h tail.start e
    change f i j k m + F f - (g i j k m + F g) = _
    omega

theorem Walk.zero (w : Walk P i j k m F) : F (fun _ _ _ _ => 0) = 0 := by
  induction w with
  | here _ => rfl
  | step _ _ _ ih => simp [ih]

/-- Count downward crossings at height y+1/2, strictly left of x. -/
def ray (x y : ℕ) : EdgeFn := fun p q _ s =>
  if p < x then (if s ≤ y then 1 else 0) - (if q ≤ y then 1 else 0) else 0

theorem Walk.sameX (w : Walk P i j k m F) (x y : ℕ) (absent : ¬ P x y) :
    F (ray x y) = F (ray (x+1) y) := by
  have eq := w.telescope (ray x y) (ray (x+1) y) (fun _ _ => 0) (by
    intro p q r s hp hr adj
    have h1 : p ≠ x ∨ q ≠ y := by
      by_contra! e
      exact absent (e.1 ▸ e.2 ▸ hp)
    have h2 : r ≠ x ∨ s ≠ y := by
      by_contra! e
      exact absent (e.1 ▸ e.2 ▸ hr)
    unfold GridAdj at adj
    unfold ray
    split_ifs <;> omega)
  omega

theorem Walk.sameY (w : Walk P u (b+1) a k F) (x y : ℕ)
    (hx : x ≤ a) (hy : y < b) (absent : ¬ P x (y+1)) :
    F (ray x (y+1)) = F (ray x y) := by
  have eq := w.telescope (ray x (y+1)) (ray x y)
    (fun p q => if p < x ∧ q = y+1 then 1 else 0) (by
      intro p q r s hp hr adj
      have h1 : p ≠ x ∨ q ≠ y+1 := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hp)
      have h2 : r ≠ x ∨ s ≠ y+1 := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hr)
      unfold GridAdj at adj
      unfold ray
      split_ifs <;> omega)
  split_ifs at eq <;> omega

theorem Walk.bottom (w : Walk P u (b+1) a k F) (x : ℕ)
    (hx : x ≤ a) (absent : ¬ P x 0) : F (ray x 0) = 0 := by
  have eq := w.telescope (ray x 0) (fun _ _ _ _ => 0)
    (fun p q => if p < x ∧ q = 0 then 1 else 0) (by
      intro p q r s hp hr adj
      have h1 : p ≠ x ∨ q ≠ 0 := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hp)
      have h2 : r ≠ x ∨ s ≠ 0 := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hr)
      unfold GridAdj at adj
      unfold ray
      split_ifs <;> omega)
  rw [w.zero] at eq
  simpa [not_lt.mpr hx] using eq

theorem Walk.right (w : Walk P u (b+1) a k F) (y : ℕ)
    (hy : y < k) (hk : k ≤ b) (within : ∀ p q, P p q → p ≤ a)
    (absent : ¬ P a y) : F (ray a y) = 0 := by
  have eq := w.telescope (ray a y) (fun _ _ _ _ => 0)
    (fun _ q => if q ≤ y then 1 else 0) (by
      intro p q r s hp hr adj
      have hp' := within _ _ hp
      have h1 : p ≠ a ∨ q ≠ y := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hp)
      have h2 : r ≠ a ∨ s ≠ y := by
        by_contra! e
        exact absent (e.1 ▸ e.2 ▸ hr)
      unfold GridAdj at adj
      unfold ray
      split_ifs <;> omega)
  rw [w.zero] at eq
  split_ifs at eq <;> omega


theorem Walk.mono (w : Walk P i j k m F) {Q : ℕ → ℕ → Prop}
    (inc : ∀ p q, P p q → Q p q) : Walk Q i j k m F := by
  induction w with
  | here h => exact .here (inc _ _ h)
  | step h adj _ ih => exact .step (inc _ _ h) adj ih

theorem Walk.above (w : Walk P i j k m F) (x : ℕ)
    (within : ∀ p q, P p q → q ≤ b) : F (ray x b) = 0 := by
  induction w with
  | here _ => rfl
  | @step i j k m u v F h adj tail ih =>
    have hj := within _ _ h
    have hm := within _ _ tail.start
    change ray x b i j k m + F (ray x b) = 0
    simp [ih, ray, hj, hm]

theorem Walk.constant (w : Walk P u (b+1) a v F)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ a) (hm : m ≤ b)
    (start : ¬ P i j) (finish : ¬ P k m) (e : GridAdj i j k m) :
    F (ray i j) = F (ray k m) := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact w.sameX _ _ start
  · exact (w.sameX _ _ finish).symm
  · exact (w.sameY _ _ hi hm finish).symm
  · exact w.sameY _ _ hk hj start

def Plus (a b : ℕ) (x : Table) (i j : ℕ) : Prop := i ≤ a ∧ j ≤ b ∧ 0 < x i j

def Good (a b : ℕ) (x : Table) (s : ℕ → ℝ) (i j : ℕ) : Prop :=
  ∃ k ≤ b, (k = b ∨ 0 < s k) ∧ ∃ F, Walk (Plus a b x) i j a k F

theorem ascend (a b : ℕ) (x : Table) (s : ℕ → ℝ)
    (up : ∀ i j, i ≤ a → j ≤ b → 0 < x i j → (i < a ∨ (j < b ∧ s j ≤ 0)) →
      ∃ k m, k ≤ a ∧ m ≤ b ∧ GridAdj i j k m ∧ x i j < x k m)
    (u : ℕ) (hu : u ≤ a) (h : 0 < x u b) : Good a b x s u b := by
  classical
  by_contra fail
  let z : Table := fun i j => if Good a b x s i j then 0 else x i j
  obtain ⟨i,hi,j,hj,H⟩ := box_max a b z
  have zp : 0 < z i j :=
    lt_of_lt_of_le (by simpa [z,fail] using h : 0 < z u b) (H u hu b le_rfl)
  have bad : ¬ Good a b x s i j := by
    intro hg
    simp [z,hg] at zp
  have pos : Plus a b x i j := ⟨hi,hj,by simpa [z,bad] using zp⟩
  have stage : i < a ∨ (j < b ∧ s j ≤ 0) := by
    by_cases he : i = a
    · subst i
      right
      by_cases hjb : j = b
      · exact False.elim (bad ⟨j, hj, .inl hjb, _, .here pos⟩)
      refine ⟨by omega, le_of_not_gt ?_⟩
      intro hsj
      exact bad ⟨j, hj, .inr hsj, _, .here pos⟩
    left
    omega
  obtain ⟨k,m,hk,hm,e,lt⟩ := up i j hi hj pos.2.2 stage
  by_cases hg : Good a b x s k m
  · obtain ⟨r,hr,hs,F,w⟩ := hg
    exact bad ⟨r,hr,hs,_,.step pos e w⟩
  exact (not_lt.mpr (H k hk m hm)) (by simpa [z,bad,hg] using lt)


/-- The signed count separates the two terminal boundary arcs. -/
theorem separate (a b : ℕ) (x : Table) (s : ℕ → ℝ)
    (corner : 0 ≤ x a b) (ord : ∀ j k, j ≤ k → k < b → s j ≤ s k)
    (down : ∀ i j, i ≤ a → j ≤ b → x i j < 0 → 0 < j →
      (i < a ∨ (j < b ∧ 0 ≤ s j)) →
      ∃ k m, k ≤ a ∧ m ≤ b ∧ GridAdj i j k m ∧ x k m < x i j)
    (u v : ℕ) (huv : u < v) (hv : v ≤ a) (g : Good a b x s u b) :
    0 ≤ x v b := by
  classical
  obtain ⟨r,hr,hs,F,w⟩ := g
  let Q : ℕ → ℕ → Prop := fun i j => (i = u ∧ j = b+1) ∨ Plus a b x i j
  let J : SumFn := fun f => f u (b+1) u b + F f
  have path : Walk Q u (b+1) a r J :=
    .step (.inl ⟨rfl,rfl⟩) (.inr (.inr (.inr ⟨rfl,rfl⟩)))
      (w.mono fun _ _ hp => .inr hp)
  have within : ∀ p q, Q p q → p ≤ a := by
    rintro p q (⟨rfl,_⟩ | h)
    · omega
    exact h.1
  have absent : ∀ p q, q ≤ b → x p q < 0 → ¬ Q p q := by
    rintro p q hq hx (⟨_,he⟩ | h)
    · omega
    exact (not_lt.mpr (le_of_lt hx)) h.2.2
  have initial : J (ray v b) = 1 := by
    have he := w.above (b := b) v (fun _ _ hp => hp.2.1)
    simp [J, he, ray, huv]
  by_contra! neg
  let z : Table := fun i j => if J (ray i j) = 1 then -x i j else 0
  obtain ⟨i,hi,j,hj,H⟩ := box_max a b z
  have zp : 0 < z i j :=
    lt_of_lt_of_le (by simpa [z,initial] using neg : 0 < z v b) (H v hv b le_rfl)
  have onPathSide : J (ray i j) = 1 := by
    by_contra ne
    simp [z,ne] at zp
  have hx : x i j < 0 := by simpa [z,onPathSide] using zp
  have notHere := absent _ _ hj hx
  have jpos : 0 < j := by
    by_contra! hj0
    have : j = 0 := by omega
    subst j
    have hb := path.bottom _ hi notHere
    omega
  have stage : i < a ∨ (j < b ∧ 0 ≤ s j) := by
    by_cases he : i = a
    · subst i
      have jb : j < b := by
        by_contra! h'
        have : j = b := by omega
        subst j
        exact (not_lt.mpr corner) hx
      have rj : r ≤ j := by
        by_contra! lt
        have he := path.right _ lt hr within notHere
        omega
      rcases hs with he | hpos
      · omega
      exact .inr ⟨jb,le_trans hpos.le (ord r j rj jb)⟩
    left
    omega
  obtain ⟨k,m,hk,hm,e,lt⟩ := down i j hi hj hx jpos stage
  have hneg := lt_trans lt hx
  have eq := path.constant hi hj hk hm notHere (absent _ _ hm hneg) e
  have side := eq.symm.trans onPathSide
  exact (not_lt.mpr (H k hk m hm)) (by simpa [z,onPathSide,side] using lt)

end Separation


/-- A single cutoff on the top edge. Positive sources and negative sinks
on the right edge are separated by the order of s. -/
theorem grid_cutoff (a b : ℕ) (x : Table) (s : ℕ → ℝ)
    (corner : 0 ≤ x a b) (ord : ∀ j k, j ≤ k → k < b → s j ≤ s k)
    (up : ∀ i j, i ≤ a → j ≤ b → 0 < x i j → (i < a ∨ (j < b ∧ s j ≤ 0)) →
      ∃ k m, k ≤ a ∧ m ≤ b ∧ GridAdj i j k m ∧ x i j < x k m)
    (down : ∀ i j, i ≤ a → j ≤ b → x i j < 0 → 0 < j → (i < a ∨ (j < b ∧ 0 ≤ s j)) →
      ∃ k m, k ≤ a ∧ m ≤ b ∧ GridAdj i j k m ∧ x k m < x i j) :
    ∃ t ≤ a, ∀ i, i < a → (i < t → x i b ≤ 0) ∧ (t ≤ i → 0 ≤ x i b) := by
  classical
  have h : ∃ t, t ≤ a ∧ (t = a ∨ 0 < x t b) := ⟨a,le_rfl,.inl rfl⟩
  obtain ⟨ht,hs⟩ := Nat.find_spec h
  refine ⟨Nat.find h,ht,?_⟩
  intro i hi
  constructor
  · intro ilt
    apply le_of_not_gt
    exact fun pos => Nat.find_min h ilt ⟨hi.le,.inr pos⟩
  intro tle
  rcases hs with ha | pos
  · omega
  rcases tle.eq_or_lt with he | lt
  · rw [← he]
    exact pos.le
  exact Separation.separate a b x s corner ord down _ i lt hi.le
    (Separation.ascend a b x s up _ ht pos)

end Routing
end
