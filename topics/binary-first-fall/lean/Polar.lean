import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Semaev

variable {ι K : Type*} [Fintype ι] [Field K]

private abbrev BoolFun (ι K : Type*) := (ι → ZMod 2) → K

noncomputable def lin (u : ι → K) (x : ι → ZMod 2) : K :=
  ∑ i, u i * (if x i = 0 then 0 else 1)

/-- A Boolean polynomial function given by a polynomial of degree at most `d`. -/
inductive LeDeg : ℕ → BoolFun ι K → Prop
  | const (d : ℕ) (c : K) : LeDeg d (fun _ => c)
  | add {d f g} : LeDeg d f → LeDeg d g → LeDeg d (f + g)
  | smul {d f} (c : K) : LeDeg d f → LeDeg d (c • f)
  | lin_mul {d f} (u : ι → K) : LeDeg d f → LeDeg (d + 1) (lin u * f)

namespace LeDeg

lemma zero (d : ℕ) : LeDeg d (0 : BoolFun ι K) := const d 0

lemma mono {d e : ℕ} {f : BoolFun ι K} (hf : LeDeg d f) (h : d ≤ e) :
    LeDeg e f := by
  induction hf generalizing e with
  | const _ c => exact const e c
  | add _ _ ih₁ ih₂ => exact (ih₁ h).add (ih₂ h)
  | smul c _ ih => exact (ih h).smul c
  | @lin_mul d f u _ ih =>
    cases e with
    | zero => omega
    | succ e => exact (ih (by omega)).lin_mul u

lemma lin (u : ι → K) : LeDeg 1 (Semaev.lin u) := by
  have h : LeDeg 0 (1 : BoolFun ι K) := LeDeg.const 0 1
  simpa only [mul_one] using h.lin_mul u

lemma mul {d e : ℕ} {f g : BoolFun ι K} (hf : LeDeg d f) (hg : LeDeg e g) :
    LeDeg (d + e) (f * g) := by
  induction hf with
  | const d c =>
    change LeDeg (d + e) (c • g)
    exact (hg.smul c).mono (by omega)
  | add _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact ih₁.add ih₂
  | smul c _ ih =>
    rw [smul_mul_assoc]
    exact ih.smul c
  | @lin_mul d f u _ ih =>
    rw [mul_assoc, show d + 1 + e = d + e + 1 by omega]
    exact ih.lin_mul u

lemma neg {d : ℕ} {f : BoolFun ι K} (hf : LeDeg d f) : LeDeg d (-f) := by
  simpa using hf.smul (-1 : K)

lemma sub {d : ℕ} {f g : BoolFun ι K} (hf : LeDeg d f) (hg : LeDeg d g) :
    LeDeg d (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {σ : Type*} (s : Finset σ) {d : ℕ} (f : σ → BoolFun ι K)
    (hf : ∀ j ∈ s, LeDeg d (f j)) : LeDeg d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LeDeg.zero (ι := ι) (K := K) d
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

end LeDeg

private def constFun (c : K) : BoolFun ι K := fun _ => c

private abbrev dot (v u : ι → K) : K := ∑ i, v i * u i

section CharacteristicTwo

variable [CharP K 2]

private noncomputable def flip (i : ι) (x : ι → ZMod 2) : ι → ZMod 2 := by
  classical
  exact Function.update x i (x i + 1)

private noncomputable def coordDiff (i : ι) : BoolFun ι K →ₗ[K] BoolFun ι K where
  toFun f x := f (flip i x) - f x
  map_add' f g := by
    ext x
    change f (flip i x) + g (flip i x) - (f x + g x) = (f (flip i x) - f x) + (g (flip i x) - g x)
    ring
  map_smul' c f := by
    ext x
    change c * f (flip i x) - c * f x = c * (f (flip i x) - f x)
    ring

omit [Fintype ι] [CharP K 2] in
private lemma coordDiff_const (i : ι) (c : K) : coordDiff i (constFun (ι := ι) c) = 0 := by
  ext x
  exact sub_self _

omit [Fintype ι] [CharP K 2] in
private lemma coordDiff_mul (i : ι) (f g : BoolFun ι K) :
    coordDiff i (f * g) = coordDiff i f * g + f * coordDiff i g + coordDiff i f * coordDiff i g := by
  ext x
  change f (flip i x) * g (flip i x) - f x * g x =
    (f (flip i x) - f x) * g x + f x * (g (flip i x) - g x) +
      (f (flip i x) - f x) * (g (flip i x) - g x)
  ring

private lemma coordDiff_lin (i : ι) (u : ι → K) :
    coordDiff i (lin u) = constFun (u i) := by
  classical
  ext x
  change (∑ j, u j * (if flip i x j = 0 then 0 else 1)) -
    (∑ j, u j * (if x j = 0 then 0 else 1)) = u i
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · change u i * (if Function.update x i (x i + 1) i = 0 then 0 else 1) -
      u i * (if x i = 0 then 0 else 1) = u i
    rw [Function.update_self]
    have hx : x i = (0 : ZMod 2) ∨ x i = 1 := by
      have hv := ZMod.val_lt (x i)
      rcases show (x i).val = 0 ∨ (x i).val = 1 by omega with h | h
      · exact Or.inl (ZMod.val_injective 2 (by exact h))
      · exact Or.inr (ZMod.val_injective 2 (by exact h))
    rcases hx with hi | hi
    · rw [hi, if_neg (show (0 : ZMod 2) + 1 ≠ 0 by decide), if_pos rfl, mul_one, mul_zero, sub_zero]
    ·
      rw [hi]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hchar : (2 : K) = 0 := CharP.cast_eq_zero K 2
      simp only [h11, if_true, one_ne_zero, if_false, mul_zero, mul_one, zero_sub]
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul, hchar, zero_mul]
  · intro j _ hji
    change u j * (if Function.update x i (x i + 1) j = 0 then 0 else 1) -
      u j * (if x j = 0 then 0 else 1) = 0
    rw [Function.update_of_ne hji, sub_self]
  · simp

/-- Strictly below the supplied degree, including the zero function at bound zero. -/
private def Below : ℕ → BoolFun ι K → Prop
  | 0, f => f = 0
  | n + 1, f => LeDeg n f

namespace Below

omit [CharP K 2] in
private lemma zero (n : ℕ) : Below n (0 : BoolFun ι K) := by
  cases n with
  | zero => rfl
  | succ n => exact LeDeg.zero n

omit [CharP K 2] in
private lemma add {n : ℕ} {f g : BoolFun ι K} (hf : Below n f) (hg : Below n g) :
    Below n (f + g) := by
  cases n with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    simp [Below, hf, hg]
  | succ n => exact LeDeg.add hf hg

omit [CharP K 2] in
private lemma smul {n : ℕ} {f : BoolFun ι K} (hf : Below n f) (c : K) :
    Below n (c • f) := by
  cases n with
  | zero =>
    change f = 0 at hf
    simp [Below, hf]
  | succ n => exact LeDeg.smul c hf

omit [CharP K 2] in
private lemma leDeg {n : ℕ} {f : BoolFun ι K} (hf : Below n f) : LeDeg n f := by
  cases n with
  | zero =>
    change f = 0 at hf
    simpa [hf] using LeDeg.zero (ι := ι) (K := K) 0
  | succ n => exact LeDeg.mono hf (Nat.le_succ _)

omit [CharP K 2] in
private lemma lin_mul {n : ℕ} {f : BoolFun ι K} (hf : Below n f) (u : ι → K) :
    Below (n + 1) (lin u * f) := by
  cases n with
  | zero =>
    change f = 0 at hf
    change LeDeg 0 (lin u * f)
    simp [hf, LeDeg.zero]
  | succ n => exact LeDeg.lin_mul u hf

omit [CharP K 2] in
private lemma sum {σ : Type*} (s : Finset σ) {n : ℕ} (f : σ → BoolFun ι K)
    (hf : ∀ j ∈ s, Below n (f j)) : Below n (∑ j ∈ s, f j) := by
  cases n with
  | zero => exact Finset.sum_eq_zero hf
  | succ n => exact LeDeg.sum s f hf

end Below

private lemma coordDiff_below (i : ι) {d : ℕ} {f : BoolFun ι K} (hf : LeDeg d f) :
    Below d (coordDiff i f) := by
  induction hf with
  | const d c => rw [show (fun _ => c) = constFun (ι := ι) c by rfl, coordDiff_const]; exact Below.zero d
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Below.add ih₁ ih₂
  | smul c _ ih => rw [LinearMap.map_smul]; exact ih.smul c
  | @lin_mul d f u hf ih =>
    rw [coordDiff_mul, coordDiff_lin]
    change LeDeg d ((u i • f + lin u * coordDiff i f) + u i • coordDiff i f)
    exact ((hf.smul (u i)).add (ih.lin_mul u)).add (ih.leDeg.smul (u i))

private noncomputable def diff (v : ι → K) : BoolFun ι K →ₗ[K] BoolFun ι K :=
  ∑ i, v i • coordDiff i

omit [CharP K 2] in
private lemma diff_apply (v : ι → K) (f : BoolFun ι K) :
    diff v f = ∑ i, v i • coordDiff i f := by
  classical
  unfold diff
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply, ih]
    rfl

omit [CharP K 2] in
private lemma diff_const (v : ι → K) (c : K) : diff v (constFun c) = 0 := by
  simp [diff_apply, coordDiff_const]

omit [Fintype ι] [CharP K 2] in
private lemma sum_at {σ : Type*} (s : Finset σ) (f : σ → BoolFun ι K)
    (x : ι → ZMod 2) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp only [Finset.sum_insert hb, Pi.add_apply, ih]

private lemma diff_lin (v u : ι → K) : diff v (lin u) = constFun (dot v u) := by
  rw [diff_apply]
  ext x
  simp only [coordDiff_lin, sum_at, Pi.smul_apply, constFun, smul_eq_mul]

private lemma diff_below (v : ι → K) {d : ℕ} {f : BoolFun ι K} (hf : LeDeg d f) :
    Below d (diff v f) := by
  rw [diff_apply]
  exact Below.sum _ _ (fun i _ => (coordDiff_below i hf).smul (v i))

private theorem diff_lin_mul (v u : ι → K) (f : BoolFun ι K) :
    diff v (lin u * f) - (dot v u • f + lin u * diff v f) =
      ∑ i, (v i * u i) • coordDiff i f := by
  classical
  ext x
  simp only [diff_apply, coordDiff_mul, coordDiff_lin, constFun, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, sum_at, Pi.smul_apply, smul_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have hcomm :
      (∑ i, v i * (lin u x * coordDiff i f x)) =
        ∑ i, lin u x * (v i * coordDiff i f x) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [← mul_assoc (v _) (u _), hcomm]
  ring

private noncomputable def forms {σ : Type*} (s : Finset σ) (u : σ → ι → K) :
    BoolFun ι K := ∏ b ∈ s, lin (u b)

omit [CharP K 2] in
private lemma forms_degree {σ : Type*} (s : Finset σ) (u : σ → ι → K) :
    LeDeg s.card (forms s u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [forms, Finset.prod_empty, Finset.card_empty]
    exact LeDeg.const 0 1
  | @insert b s hb ih =>
    simpa [forms, Finset.prod_insert hb, Finset.card_insert_of_notMem hb] using ih.lin_mul (u b)

private noncomputable def derivative {σ : Type*} [DecidableEq σ] (v : ι → K)
    (s : Finset σ) (u : σ → ι → K) : BoolFun ι K :=
  ∑ b ∈ s, dot v (u b) • forms (s.erase b) u

omit [CharP K 2] in
private lemma derivative_insert {σ : Type*} [DecidableEq σ] (v : ι → K)
    (s : Finset σ) (u : σ → ι → K) (b : σ) (hb : b ∉ s) :
    derivative v (insert b s) u =
      dot v (u b) • forms s u + lin (u b) * derivative v s u := by
  unfold derivative
  rw [Finset.sum_insert hb, Finset.erase_insert hb, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
  rw [Finset.erase_insert_of_ne hbc]
  have hbe : b ∉ s.erase c := fun h => hb (Finset.mem_of_mem_erase h)
  rw [show forms (insert b (s.erase c)) u = lin (u b) * forms (s.erase c) u by
    simp [forms, Finset.prod_insert hbe]]
  exact (mul_smul_comm _ _ _).symm

private lemma diff_forms_below {σ : Type*} [DecidableEq σ] (v : ι → K)
    (s : Finset σ) (u : σ → ι → K) :
    Below (s.card - 1) (diff v (forms s u) - derivative v s u) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [forms, derivative, Below, show (1 : BoolFun ι K) = constFun 1 from rfl, diff_const]
  | @insert b s hb ih =>
    rw [Finset.card_insert_of_notMem hb, Nat.add_sub_cancel, derivative_insert v s u b hb]
    rw [show forms (insert b s) u = lin (u b) * forms s u by simp [forms, Finset.prod_insert hb]]
    by_cases hs : s = ∅
    · subst s
      simp [forms, derivative, Below, diff_lin]
      ext x
      simp [constFun]
    · have hcard : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      have hrem : Below s.card
          (diff v (lin (u b) * forms s u) -
            (dot v (u b) • forms s u + lin (u b) * diff v (forms s u))) := by
        rw [diff_lin_mul]
        exact Below.sum _ _ (fun i _ => (coordDiff_below i (forms_degree s u)).smul _)
      have hlow := ih.lin_mul (u b)
      rw [Nat.sub_add_cancel (show 1 ≤ s.card by omega)] at hlow
      convert hrem.add hlow using 1
      ring

private noncomputable def iter {τ : Type*} (v : τ → ι → K) :
    List τ → BoolFun ι K →ₗ[K] BoolFun ι K
  | [] => LinearMap.id
  | a :: as => (iter v as).comp (diff (v a))

private lemma iter_below {τ : Type*} (v : τ → ι → K) (as : List τ) (f : BoolFun ι K)
    (hf : Below as.length f) : iter v as f = 0 := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih _ (diff_below (v a) hf)

private lemma iter_cons_forms {τ : Type*} [DecidableEq τ] (v : τ → ι → K)
    (a : τ) (as : List τ) (s : Finset τ) (u : τ → ι → K)
    (hcard : s.card = as.length + 1) :
    iter v (a :: as) (forms s u) =
      ∑ b ∈ s, dot (v a) (u b) • iter v as (forms (s.erase b) u) := by
  have hrem := diff_forms_below (v a) s u
  rw [hcard, Nat.add_sub_cancel] at hrem
  have heq := iter_below v as _ hrem
  rw [map_sub, sub_eq_zero] at heq
  change iter v as (diff (v a) (forms s u)) = _
  rw [heq, derivative, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact LinearMap.map_smul _ _ _

private lemma iter_forms_eq_one {τ : Type*} [DecidableEq τ] (v u : τ → ι → K)
    (as : List τ) (hnd : as.Nodup)
    (hpair : ∀ a b, dot (v a) (u b) = if b = a then 1 else 0) :
    iter v as (forms as.toFinset u) = 1 := by
  induction as with
  | nil => simp [iter, forms]
  | cons a as ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ as.toFinset := by simpa
    rw [List.toFinset_cons, iter_cons_forms _ _ _ _ _
      (by rw [Finset.card_insert_of_notMem ha', List.toFinset_card_of_nodup hnd])]
    rw [Finset.sum_eq_single a]
    · rw [Finset.erase_insert ha', ih hnd, hpair, if_pos rfl, one_smul]
    · intro b _ hba
      rw [hpair, if_neg hba, zero_smul]
    · simp

private lemma iter_forms_eq_zero {τ : Type*} [DecidableEq τ] (v u : τ → ι → K)
    (as : List τ) (s : Finset τ) (b : τ) (hb : b ∈ s) (hcard : s.card = as.length)
    (hpair : ∀ a, dot (v a) (u b) = 0) :
    iter v as (forms s u) = 0 := by
  induction as generalizing s with
  | nil =>
    have hs : 0 < s.card := Finset.card_pos.mpr ⟨_, hb⟩
    exact (Nat.ne_of_gt hs (show s.card = 0 from hcard)).elim
  | cons a as ih =>
    rw [iter_cons_forms _ _ _ _ _ hcard]
    apply Finset.sum_eq_zero
    intro c hc
    by_cases hcb : c = b
    · rw [hcb, hpair, zero_smul]
    · have he : b ∈ s.erase c := Finset.mem_erase.mpr ⟨Ne.symm hcb, hb⟩
      have hcard' : (s.erase c).card = as.length := by
        rw [Finset.card_erase_of_mem hc, hcard]
        rfl
      rw [ih _ he hcard', smul_zero]

variable {τ : Type*} [Fintype τ]

/-- Take one weighted Boolean difference for each direction, then evaluate at zero. -/
noncomputable def polar (v : τ → ι → K) : BoolFun ι K →ₗ[K] K :=
  (show BoolFun ι K →ₗ[K] K from
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).comp (iter v Finset.univ.toList)

/-- Polarization annihilates Boolean polynomial functions below its order. -/
theorem polar_eq_zero_of_leDeg (v : τ → ι → K) {d : ℕ} {f : BoolFun ι K}
    (hf : LeDeg d f) (hd : d < Fintype.card τ) : polar v f = 0 := by
  have hbelow : Below (Finset.univ : Finset τ).toList.length f := by
    rw [Finset.length_toList, Finset.card_univ]
    cases h : Fintype.card τ with
    | zero => omega
    | succ d' => exact hf.mono (by omega)
  change iter v Finset.univ.toList f 0 = 0
  rw [iter_below _ _ _ hbelow]
  rfl

/-- A product paired with the identity matrix of directions has polarization one. -/
theorem polar_prod_eq_one [DecidableEq τ] (v u : τ → ι → K)
    (hpair : ∀ a b, (∑ i, v a i * u b i) = (if b = a then 1 else 0)) :
    polar v (∏ b, lin (u b)) = 1 := by
  change iter v (Finset.univ : Finset τ).toList (forms Finset.univ u) 0 = 1
  have h := iter_forms_eq_one v u (Finset.univ : Finset τ).toList (Finset.nodup_toList _) hpair
  rw [Finset.toList_toFinset] at h
  rw [h]
  rfl

/-- A factor perpendicular to every direction forces the polarization to vanish. -/
theorem polar_prod_eq_zero (v u : τ → ι → K) (b : τ)
    (hpair : ∀ a, (∑ i, v a i * u b i) = 0) :
    polar v (∏ b, lin (u b)) = 0 := by
  classical
  change iter v (Finset.univ : Finset τ).toList (forms Finset.univ u) 0 = 0
  rw [iter_forms_eq_zero v u _ _ b (Finset.mem_univ b) (Finset.length_toList _).symm hpair]
  rfl

end CharacteristicTwo

end Semaev
