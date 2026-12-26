import GDots

/-!
Finite interpolation for convex functions with unit Lipschitz gradient.

For each input `z`, maximize a real level `a` over slopes `p` subject to the
quadratic upper bounds in `Fits`. These are the terms of a finite minimum.
Each term has the same curvature in `p`, so their minimum is strongly concave.

We prove attainment using only completeness of the real numbers. The midpoint
bound puts any two near-maximizing slopes close together. Their coordinate
intervals then have a common point, which attains the supremum.
-/

noncomputable section
namespace Average
namespace Interpolation

variable {n m : ℕ} (x g : Fin m → V n) (v : Fin m → ℝ)

/-- A level below every quadratic at the given input and slope. -/
private def Fits (z p : V n) (a : ℝ) : Prop :=
  ∀ i, a ≤ v i + dot p (z - x i) - sq (p - g i) / 2

private def levels (z : V n) : Set ℝ := {a | ∃ p, Fits x g v z p a}

variable {x g v} {z p q : V n} {a b : ℝ}

private lemma shift (ha : Fits x g v z p a) (y : V n) :
    Fits x g v y p (a + dot p (y - z)) := by
  intro i
  have hi := ha i
  simp only [sd] at hi ⊢
  linarith only [hi]

/-- Moving between two feasible slopes raises the interpolated level by
the same quadratic correction for every constraint. -/
private lemma chord (ha : Fits x g v z p a) (hb : Fits x g v z q b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Fits x g v z ((1-t) • p + t • q)
      ((1-t) * a + t * b + t * (1-t) * sq (p-q) / 2) := by
  intro i
  have hsq : sq ((1-t) • p + t • q - g i) =
      (1-t) * sq (p - g i) + t * sq (q - g i) - t * (1-t) * sq (p-q) := by
    simp only [sq, sd, ad, md, dc]
    ring
  rw [hsq, da, dm, dm]
  linarith only [mul_le_mul_of_nonneg_left (ha i) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hb i) ht]

private lemma remove_error {A B C : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → A ≤ B + t * C) : A ≤ B := by
  by_contra! h'
  have hp : 0 < |C| + 1 := by linarith only [abs_nonneg C]
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr h') hp))
  have hl := (lt_div_iff₀ hp).mp (lt_min_iff.mp ht').2
  linarith only [hl, h t ht (lt_min_iff.mp ht').1.le, ht,
    mul_le_mul_of_nonneg_left (le_abs_self C) ht.le]

variable [NeZero m]

private lemma levels_nonempty (x g : Fin m → V n) (v : Fin m → ℝ) (z : V n) :
    (levels x g v z).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => v i + dot 0 (z - x i) - sq (0 - g i) / 2) Finset.univ_nonempty
  exact ⟨_, 0, fun j => hi j (Finset.mem_univ j)⟩

private lemma levels_bounded (x g : Fin m → V n) (v : Fin m → ℝ) (z : V n) :
    BddAbove (levels x g v z) := by
  refine ⟨v 0 + dot (g 0) (z - x 0) + sq (z - x 0) / 2, ?_⟩
  rintro a ⟨p, hp⟩
  have h := hp 0
  have h' := snn ((p - g 0) - (z - x 0))
  simp only [sq, sd, dc] at h h' ⊢
  linarith only [h, h']

private lemma bound (ha : Fits x g v z p a) : a ≤ sSup (levels x g v z) :=
  le_csSup (levels_bounded x g v z) ⟨p, ha⟩

/-- We use a quadratic tolerance so the corresponding coordinate intervals
have radius linear in `r`. -/
private def Near (x g : Fin m → V n) (v : Fin m → ℝ) (z p : V n) (r : ℝ) : Prop :=
  0 < r ∧ Fits x g v z p (sSup (levels x g v z) - r^2 / 4)

private lemma near_exists (x g : Fin m → V n) (v : Fin m → ℝ) (z : V n)
    {r : ℝ} (hr : 0 < r) : ∃ p, Near x g v z p r := by
  have hlt : sSup (levels x g v z) - r^2 / 4 < sSup (levels x g v z) := by
    linarith only [sq_pos_of_pos hr]
  obtain ⟨a, ⟨p, hp⟩, ha⟩ := exists_lt_of_lt_csSup (levels_nonempty x g v z) hlt
  exact ⟨p, hr, fun i => ha.le.trans (hp i)⟩

private lemma overlap {r s : ℝ} (hp : Near x g v z p r) (hq : Near x g v z q s)
    (j : Fin n) : p j - r ≤ q j + s := by
  have hmid := bound (chord hp.2 hq.2 (t := 1/2) (by norm_num) (by norm_num))
  have hd : sq (p-q) ≤ r^2 + s^2 := by linarith only [hmid]
  have hj : (p j - q j)^2 ≤ sq (p-q) := by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun k => (p-q) k * (p-q) k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hab : |p j - q j| ≤ |r+s| := sq_le_sq.mp (by
    linarith only [hj, hd, mul_pos hp.1 hq.1])
  rw [abs_of_pos (add_pos hp.1 hq.1)] at hab
  linarith only [le_abs_self (p j - q j), hab]

/-- Each coordinate is the supremum of the left endpoints. Pairwise overlap
makes every right endpoint an upper bound for this supremum. -/
private lemma common (x g : Fin m → V n) (v : Fin m → ℝ) (z : V n) :
    ∃ p : V n, ∀ q r, Near x g v z q r → ∀ j, |(q-p) j| ≤ r := by
  let L (j : Fin n) := {u : ℝ | ∃ q r, Near x g v z q r ∧ u = q j - r}
  have hne (j) : (L j).Nonempty := by
    obtain ⟨q, hq⟩ := near_exists x g v z zero_lt_one
    exact ⟨_, q, 1, hq, rfl⟩
  have hub {q r} (hq : Near x g v z q r) (j) : ∀ u ∈ L j, u ≤ q j + r := by
    rintro _ ⟨p, s, hp, rfl⟩
    exact overlap hp hq j
  refine ⟨fun j => sSup (L j), ?_⟩
  intro q r h j
  have hi := csSup_le (hne j) (hub h j)
  have lo := le_csSup (s := L j) (a := q j - r) ⟨q j + r, hub h j⟩ ⟨q, r, h, rfl⟩
  rw [Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith only [hi], by linarith only [lo]⟩

/-- Bound each quadratic at a nearby slope by its tangent at the common
point. The linear error tends to zero with the coordinate radius. -/
private lemma attain (x g : Fin m → V n) (v : Fin m → ℝ) (z : V n) :
    ∃ p, Fits x g v z p (sSup (levels x g v z)) := by
  obtain ⟨p, hp⟩ := common x g v z
  refine ⟨p, ?_⟩
  intro i
  let w := (z - x i) - (p - g i)
  refine remove_error (C := 1 + ∑ j, |w j|) ?_
  intro r hr hr'
  obtain ⟨q, hq⟩ := near_exists x g v z hr
  have hdot : dot (q-p) w ≤ r * ∑ j, |w j| := by
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp q r hq j) (abs_nonneg _)
  have hquad : sSup (levels x g v z) - r^2 / 4 ≤
      v i + dot p (z - x i) - sq (p - g i) / 2 + dot (q-p) w := by
    have h := hq.2 i
    have hs := snn (q-p)
    unfold w
    simp only [sq, sd, dc] at h hs ⊢
    linarith only [h, hs]
  linarith only [hquad, hdot, mul_le_mul_of_nonneg_left hr' hr.le, hr]

/-- Compare a maximizing slope with a point a fraction `t` of the way
toward any other feasible slope. After division by `t`, the error is
linear in `t`, which yields the sharp coefficient one half. -/
private lemma sharp (hp : Fits x g v z p (sSup (levels x g v z)))
    (hq : Fits x g v z q b) : b + sq (p-q) / 2 ≤ sSup (levels x g v z) := by
  refine remove_error (C := sq (p-q) / 2) ?_
  intro t ht ht'
  have h := bound (chord hp hq ht.le ht')
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

/-- Each maximizing slope supports the value function. Adding the two sharp
estimates at distinct inputs bounds the squared distance between slopes. -/
private lemma model {G : V n → V n}
    (hG : ∀ z, Fits x g v z (G z) (sSup (levels x g v z))) :
    Model 0 (fun z => sSup (levels x g v z)) G := by
  constructor
  · intro z y
    simp only [zero_div, zero_mul, add_zero]
    exact bound (shift (hG z) y)
  · intro z y
    have h1 := sharp (hG y) (shift (hG z) y)
    have h2 := sharp (hG z) (shift (hG y) z)
    have hs := snn ((z-y) - (G z - G y))
    simp only [sq, sd, dc] at h1 h2 hs ⊢
    linarith only [h1, h2, hs]

/-- The data make the prescribed slope feasible at its own level. The
constraint indexed by that site forces equality in both value and slope. -/
private lemma at_site
    (h : ∀ i j, dot (g j) (x i - x j) + sq (g i - g j) / 2 ≤ v i - v j)
    {G : V n → V n} (hG : ∀ z, Fits x g v z (G z) (sSup (levels x g v z)))
    (i : Fin m) : sSup (levels x g v (x i)) = v i ∧ G (x i) = g i := by
  have hi : Fits x g v (x i) (g i) (v i) := by
    intro j
    have hj := h j i
    simp only [sq, sd, dc] at hj ⊢
    linarith only [hj]
  have h1 := bound hi
  have h2 := hG (x i) i
  rw [sub_self, zd] at h2
  exact ⟨by linarith only [h1, h2, snn (G (x i) - g i)],
    sub_eq_zero.mp (sz (by linarith only [h1, h2]))⟩

end Interpolation

open Interpolation in
/-- Pairwise unit-smooth convex interpolation inequalities suffice to
extend finite value and gradient data to all of Euclidean space. -/
theorem extend {n m : ℕ} [NeZero m] (x g : Fin m → V n) (v : Fin m → ℝ)
    (h : ∀ i j, dot (g j) (x i - x j) + sq (g i - g j) / 2 ≤ v i - v j) :
    ∃ (f : V n → ℝ) (G : V n → V n),
      Model 0 f G ∧ (∀ i, f (x i) = v i) ∧ (∀ i, G (x i) = g i) := by
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice (attain x g v)
  exact ⟨_, G, model hG, fun i => (at_site h hG i).1, fun i => (at_site h hG i).2⟩

end Average
