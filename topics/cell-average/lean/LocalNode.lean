import MovingPoly

/-!
A simple common zero persists under coefficient perturbations.
Subtract the perturbed pair multiplied by the original inverse Jacobian
from the identity. The new map has small divided differences near the
original zero. A local contraction argument then supplies nearby zeros.
-/

noncomputable section
namespace CellAverage
namespace LocalNode

abbrev Pt := ℝ × ℝ

def gap (z w : Pt) : ℝ := |z.1 - w.1| + |z.2 - w.2|

theorem gap_self (z : Pt) : gap z z = 0 := by simp [gap]

theorem gap_symm (z w : Pt) : gap z w = gap w z := by
  unfold gap
  rw [abs_sub_comm z.1, abs_sub_comm z.2]

theorem triangle (z u w : Pt) : gap z w ≤ gap z u + gap u w := by
  unfold gap
  linarith only [abs_sub_le z.1 u.1 w.1, abs_sub_le z.2 u.2 w.2]

theorem left_gap (z w : Pt) : |z.1 - w.1| ≤ gap z w :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem right_gap (z w : Pt) : |z.2 - w.2| ≤ gap z w :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem gap_nonneg (z w : Pt) : 0 ≤ gap z w :=
  (abs_nonneg _).trans (left_gap z w)

theorem eq_of_gap_le {z w : Pt} (h : gap z w ≤ 0) : z = w :=
  Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp ((left_gap _ _).trans h)))
    (sub_eq_zero.mp (abs_nonpos_iff.mp ((right_gap _ _).trans h)))

def Together (z : ℕ → Pt) (c : Pt) : Prop :=
  Near (fun i => (z i).1) c.1 ∧ Near (fun i => (z i).2) c.2

theorem gap_limit {z w : ℕ → Pt} {c d : Pt} (hz : Together z c) (hw : Together w d) :
    Near (fun i => gap (z i) (w i)) (gap c d) :=
  (hz.1.sub hw.1).norm.add (hz.2.sub hw.2).norm

theorem const_limit (c : Pt) : Together (fun _ => c) c :=
  ⟨Near.const _, Near.const _⟩

def size (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem size_pos (i : ℕ) : 0 < size i := by unfold size; positivity

theorem size_limit : Near size 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun i hi => ?_⟩
  rw [sub_zero, abs_of_pos (size_pos i)]
  exact (one_div_le_one_div_of_le (by positivity : 0 < (N : ℝ) + 1)
    (add_le_add_left (Nat.cast_le.mpr hi) 1)).trans_lt hN

theorem limit_of_gap {z : ℕ → Pt} {c : Pt}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, gap (z i) c < ε) : Together z c := by
  constructor <;> intro ε hε <;> obtain ⟨N,hN⟩ := h ε hε <;> refine ⟨N, fun i hi => ?_⟩
  · exact (left_gap _ _).trans_lt (hN i hi)
  · exact (right_gap _ _).trans_lt (hN i hi)

theorem shrink {z : ℕ → Pt} {c : Pt} (h : ∀ i, gap (z i) c ≤ size i) :
    Together z c := by
  apply limit_of_gap
  intro ε hε
  obtain ⟨N,hN⟩ := size_limit ε hε
  refine ⟨N, fun i hi => (h i).trans_lt ?_⟩
  simpa only [sub_zero,abs_of_pos (size_pos i)] using hN i hi

/-- Compactness for the two coordinates follows by putting them
in the first column of a bounded table. -/
theorem select {z : ℕ → Pt} {c : Pt} {ρ : ℝ}
    (ha : |c.1| + ρ ≤ 1) (hb : |c.2| + ρ ≤ 1)
    (hz : ∀ i, gap (z i) c ≤ ρ) :
    ∃ (σ : ℕ → ℕ) (w : Pt), (∀ i, i ≤ σ i) ∧ Together (fun i => z (σ i)) w := by
  let A : ℕ → Table := fun i j _ => if j = 0 then (z i).1 else (z i).2
  have unit (x y : ℝ) (a : |y| + ρ ≤ 1) (b : |x-y| ≤ ρ) : |x| ≤ 1 := by
    have h := abs_sub_le x y 0
    simp only [sub_zero] at h
    linarith
  have bound (i j k : ℕ) (_ : j ≤ 1) (_ : k ≤ 1) : |A i j k| ≤ 1 := by
    dsimp only [A]
    split
    · exact unit _ _ ha ((left_gap _ _).trans (hz i))
    · exact unit _ _ hb ((right_gap _ _).trans (hz i))
  obtain ⟨σ,B,hσ,hB⟩ := table_compact A 1 bound
  refine ⟨σ, (B 0 0,B 1 0), hσ, ?_, ?_⟩
  · simpa [A] using hB 0 0 (by decide) (by decide)
  · simpa [A] using hB 1 0 (by decide) (by decide)

def Contracts (f : Pt → Pt) (c : Pt) (ρ : ℝ) : Prop :=
  ∀ z w, gap z c ≤ ρ → gap w c ≤ ρ → gap (f z) (f w) ≤ gap z w / 2

/-- A contraction that preserves a ball has arbitrarily small
residuals there. Otherwise, applying it once near the infimum
would give a residual strictly below the infimum. -/
theorem approx {f : Pt → Pt} {c : Pt} {ρ : ℝ} (hρ : 0 < ρ)
    (h : Contracts f c ρ) (into : ∀ z, gap z c ≤ ρ → gap (f z) c ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) : ∃ z, gap z c ≤ ρ ∧ gap (f z) z ≤ ε := by
  let S : Set ℝ := {t | ∃ z, gap z c ≤ ρ ∧ gap (f z) z = t}
  have ne : S.Nonempty := ⟨_, c, by rw [gap_self]; exact hρ.le, rfl⟩
  have lo : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact gap_nonneg _ _
  have e : sInf S < ε := by
    by_contra! b
    obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := exists_lt_of_csInf_lt ne
      (lt_add_of_pos_right (sInf S) (hε.trans_le b))
    have a := csInf_le lo (show gap (f (f z)) (f z) ∈ S from ⟨f z, into _ hz, rfl⟩)
    linarith only [ht, a, h _ _ (into _ hz) hz]
  obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := exists_lt_of_csInf_lt ne e
  exact ⟨z,hz,ht.le⟩

/-- The residual of the centre also bounds the displacement of the
fixed point. This bound will yield convergence as the coefficients vary. -/
theorem fixed_at {f : Pt → Pt} {c : Pt} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : |c.1| + ρ ≤ 1) (hb : |c.2| + ρ ≤ 1)
    (h : Contracts f c ρ) (hc : gap (f c) c ≤ ρ / 2) :
    ∃ w, f w = w ∧ gap w c ≤ 2 * gap (f c) c := by
  have step (z : Pt) (hz : gap z c ≤ ρ) :
      gap (f z) c ≤ gap z c / 2 + gap (f c) c :=
    (triangle _ (f c) _).trans (add_le_add_left (h z c hz (by rw [gap_self]; exact hρ.le)) _)
  have into (z : Pt) (hz : gap z c ≤ ρ) : gap (f z) c ≤ ρ := by
    linarith only [step z hz, hz, hc]
  choose z hz hr using fun i => approx hρ h into (size_pos i)
  obtain ⟨σ,w,hσ,hw⟩ := select ha hb hz
  have hwρ : gap w c ≤ ρ :=
    (gap_limit hw (const_limit c)).le (Near.const ρ) (fun _ => hz _)
  have e (i : ℕ) : gap (f w) w ≤ size (σ i) + 2 * gap (z (σ i)) w := by
    have a := h (z (σ i)) w (hz _) hwρ
    rw [gap_symm (f _) (f w)] at a
    linarith only [a, hr (σ i), gap_nonneg (z (σ i)) w,
      triangle (f w) (f (z (σ i))) w, triangle (f (z (σ i))) (z (σ i)) w]
  have lim := (size_limit.comp hσ).add ((Near.const 2).mul (gap_limit hw (const_limit w)))
  have b := (Near.const (gap (f w) w)).le lim e
  rw [gap_self, mul_zero, add_zero] at b
  have fix := eq_of_gap_le b
  have move := step w hwρ
  rw [fix] at move
  exact ⟨w, fix, by linarith only [move]⟩

theorem stable {f : ℕ → Pt → Pt} {c : Pt}
    (ha : |c.1| < 1) (hb : |c.2| < 1)
    (move : Together (fun i => f i c) c)
    (locality : ∃ δ : ℝ, 0 < δ ∧ ∃ K, ∀ i ≥ K, Contracts (f i) c δ) :
    ∃ z : ℕ → Pt, Together z c ∧ ∃ N, ∀ i ≥ N, f i (z i) = z i := by
  obtain ⟨δ,hδ,K,hK⟩ := locality
  let ρ := min δ (min (1 - |c.1|) (1 - |c.2|))
  have hρ : 0 < ρ :=
    lt_min hδ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hδ' : ρ ≤ δ := min_le_left _ _
  have ab : ρ ≤ min (1 - |c.1|) (1 - |c.2|) := min_le_right _ _
  have a : |c.1| + ρ ≤ 1 := by linarith only [ab.trans (min_le_left _ _)]
  have b : |c.2| + ρ ≤ 1 := by linarith only [ab.trans (min_le_right _ _)]
  have lim := gap_limit move (const_limit c)
  rw [gap_self] at lim
  have small (ε : ℝ) (hε : 0 < ε) : ∃ M, ∀ i ≥ M, gap (f i c) c < ε / 2 := by
    obtain ⟨M,hM⟩ := lim _ (half_pos hε)
    refine ⟨M,fun i hi => ?_⟩
    simpa only [sub_zero, abs_of_nonneg (gap_nonneg _ _)] using hM i hi
  obtain ⟨M,hM⟩ := small ρ hρ
  let N := max K M
  have sol (i : ℕ) : ∃ w, N ≤ i → f i w = w ∧ gap w c ≤ 2 * gap (f i c) c := by
    by_cases hi : N ≤ i
    · have h : Contracts (f i) c ρ :=
        fun z w hz hw => hK i (le_of_max_le_left hi) z w (hz.trans hδ') (hw.trans hδ')
      obtain ⟨w,hw⟩ := fixed_at hρ a b h (hM i (le_of_max_le_right hi)).le
      exact ⟨w, fun _ => hw⟩
    · exact ⟨c,fun h => (hi h).elim⟩
  choose z hz using sol
  refine ⟨z, limit_of_gap ?_, N, fun i hi => (hz i hi).1⟩
  intro ε hε
  obtain ⟨L,hL⟩ := small ε hε
  refine ⟨max N L, fun i hi => ?_⟩
  linarith only [(hz i (le_of_max_le_left hi)).2, hL i (le_of_max_le_right hi)]

def atPt (p : Poly) (z : Pt) := val p z.1 z.2

/-- The two divided differences control the change between any two
points, including pairs that share one coordinate. -/
theorem component {n : ℕ} {p : Poly} (d : Degree n p) {z w : Pt}
    (a : |val (dx w.1 p) z.1 z.2| < 1 / 4)
    (b : |val (dy w.1 w.2 p) z.1 z.2| < 1 / 4) :
    |atPt p z - atPt p w| ≤ gap z w / 4 := by
  unfold atPt gap
  rw [← d.telescope]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left a.le (abs_nonneg (z.1 - w.1)),
    mul_le_mul_of_nonneg_left b.le (abs_nonneg (z.2 - w.2))]

/-- If no fixed ball and tail work, take violating pairs in balls
of radius 1/(i+1). Both points then approach the base point. The
divided differences must converge to its zero partial derivatives. -/
theorem uniform {n : ℕ} {p : Poly} {P : ℕ → Poly} {c : Pt}
    (d : Degree n p) (h : ∀ i, Degree n (P i))
    (t : ∀ v : Table, Near (fun i => P i v) (p v))
    (a : partialX p c.1 c.2 = 0) (b : partialY p c.1 c.2 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N, ∀ i ≥ N, ∀ z w, gap z c ≤ δ → gap w c ≤ δ →
      |atPt (P i) z - atPt (P i) w| ≤ gap z w / 4 := by
  by_contra! bad
  choose σ hσ z w hz hw fail using fun i => bad (size i) (size_pos i) i
  have h' (i : ℕ) := h (σ i)
  have t' (v : Table) := (t v).comp hσ
  have u := shrink hz
  have v := shrink hw
  have ax := near_dx (P:=fun i => P (σ i)) d h' t' v.1 u.1 u.2
  have ay := near_dy (P:=fun i => P (σ i)) d h' t' v.1 v.2 u.1 u.2
  rw [dx_self, a] at ax
  rw [dy_self, b] at ay
  obtain ⟨K,hK⟩ := ax (1/4) (by norm_num)
  obtain ⟨L,hL⟩ := ay (1/4) (by norm_num)
  apply (fail (max K L)).not_ge
  apply component (h _)
  · simpa only [sub_zero] using hK _ (le_max_left K L)
  · simpa only [sub_zero] using hL _ (le_max_right K L)

/-- Suppose the limiting map fixes the centre and has zero derivative
there. The perturbed maps have nearby fixed points for all sufficiently
large indices. -/
theorem pair {n : ℕ} {p u : Poly} {P U : ℕ → Poly} {c : Pt}
    (dp : Degree n p) (du : Degree n u)
    (dP : ∀ i, Degree n (P i)) (dU : ∀ i, Degree n (U i))
    (cp : ∀ v : Table, Near (fun i => P i v) (p v))
    (cu : ∀ v : Table, Near (fun i => U i v) (u v))
    (ha : |c.1| < 1) (hb : |c.2| < 1)
    (fp : atPt p c = c.1) (fu : atPt u c = c.2)
    (px : partialX p c.1 c.2 = 0) (py : partialY p c.1 c.2 = 0)
    (ux : partialX u c.1 c.2 = 0) (uy : partialY u c.1 c.2 = 0) :
    ∃ z : ℕ → Pt, Together z c ∧
      ∃ N, ∀ i ≥ N, (atPt (P i) (z i), atPt (U i) (z i)) = z i := by
  let f : ℕ → Pt → Pt := fun i z => (atPt (P i) z, atPt (U i) z)
  apply stable (f:=f) ha hb
  · have vp := near_val dp dP cp (Near.const c.1) (Near.const c.2)
    have vu := near_val du dU cu (Near.const c.1) (Near.const c.2)
    unfold atPt at fp fu
    rw [fp] at vp
    rw [fu] at vu
    exact ⟨vp,vu⟩
  · obtain ⟨δ,hδ,K,hK⟩ := uniform dp dP cp px py
    obtain ⟨ε,hε,L,hL⟩ := uniform du dU cu ux uy
    refine ⟨min δ ε, lt_min hδ hε, max K L, ?_⟩
    intro i hi z w hz hw
    have a := hK i (le_of_max_le_left hi) z w (le_min_iff.mp hz).1 (le_min_iff.mp hw).1
    have b := hL i (le_of_max_le_right hi) z w (le_min_iff.mp hz).2 (le_min_iff.mp hw).2
    apply (add_le_add a b).trans
    exact le_of_eq (by ring)

def adjust (j k : ℕ) (a b d : ℝ) (p u : Poly) : Poly :=
  fun v => 1 * v j k + d⁻¹ * (a * p v + b * u v)

theorem adjust_degree {n : ℕ} {p u : Poly} (dp : Degree n p) (du : Degree (n+1) u)
    {j k : ℕ} (hjk : j + k ≤ 1) (a b d : ℝ) :
    Degree (n+1) (adjust j k a b d p u) :=
  .step j k 1 (by omega) ((((dp.mono (Nat.le_succ n)).constMul a).plus
    (du.constMul b)).constMul d⁻¹)

theorem adjust_limit {p u : Poly} {P U : ℕ → Poly}
    (cp : ∀ v : Table, Near (fun i => P i v) (p v))
    (cu : ∀ v : Table, Near (fun i => U i v) (u v))
    (j k : ℕ) (a b d : ℝ) (v : Table) :
    Near (fun i => adjust j k a b d (P i) (U i) v) (adjust j k a b d p u v) :=
  (Near.const (1 * v j k)).add ((Near.const d⁻¹).mul
    (((Near.const a).mul (cp v)).add ((Near.const b).mul (cu v))))

/-- The negative adjugate is invertible when the original determinant
is nonzero. Thus the adjusted map can fix only common zeros. -/
theorem recover {p u : Poly} {z : Pt} {a b e f d : ℝ} (det : a*f - e*b = d)
    (hd : d ≠ 0)
    (fix : (atPt (adjust 1 0 (-f) b d p u) z, atPt (adjust 0 1 e (-a) d p u) z) = z) :
    atPt p z = 0 ∧ atPt u z = 0 := by
  have hx := congrArg Prod.fst fix
  have hy := congrArg Prod.snd fix
  simp only [atPt, val, adjust, pow_zero, pow_one, one_mul, mul_one] at hx hy
  have x : -f * atPt p z + b * atPt u z = 0 :=
    (mul_eq_zero.mp (add_eq_left.mp hx)).resolve_left (inv_ne_zero hd)
  have y : e * atPt p z + -a * atPt u z = 0 :=
    (mul_eq_zero.mp (add_eq_left.mp hy)).resolve_left (inv_ne_zero hd)
  constructor <;> apply mul_left_cancel₀ hd <;> rw [← det, mul_zero]
  · linarith only [congrArg (a * ·) x, congrArg (b * ·) y]
  · linarith only [congrArg (e * ·) x, congrArg (f * ·) y]

end LocalNode

open LocalNode in
/-- Every simple interior intersection persists along bounded-degree
perturbations. The coordinates of the selected intersections converge
to the original point. -/
theorem local_node {n : ℕ} {q b : Poly} {Q B : ℕ → Poly} {s r : ℝ}
    (dq : Degree n q) (db : Degree (n+1) b)
    (dQ : ∀ i, Degree n (Q i)) (dB : ∀ i, Degree (n+1) (B i))
    (cq : ∀ v : Table, Near (fun i => Q i v) (q v))
    (cb : ∀ v : Table, Near (fun i => B i v) (b v))
    (hs : |s| < 1) (hr : |r| < 1)
    (hx : val q s r = 0) (hy : val b s r = 0) (hj : jac q b s r ≠ 0) :
    ∃ x y : ℕ → ℝ, Near x s ∧ Near y r ∧
      ∃ N, ∀ i ≥ N, val (Q i) (x i) (y i) = 0 ∧ val (B i) (x i) (y i) = 0 := by
  let a := partialX q s r
  let t := partialY q s r
  let e := partialX b s r
  let f := partialY b s r
  let d := jac q b s r
  have det : a*f-e*t = d := rfl
  have hd : d ≠ 0 := hj
  have X := adjust_degree dq db (j:=1) (k:=0) (by decide) (-f) t d
  have Y := adjust_degree dq db (j:=0) (k:=1) (by decide) e (-a) d
  have p := pair (c:=(s,r)) X Y
    (fun i => adjust_degree (dQ i) (dB i) (by decide) (-f) t d)
    (fun i => adjust_degree (dQ i) (dB i) (by decide) e (-a) d)
    (adjust_limit cq cb 1 0 (-f) t d) (adjust_limit cq cb 0 1 e (-a) d)
    hs hr
  have fixX : atPt (adjust 1 0 (-f) t d q b) (s,r) = s := by
    unfold val at hx hy
    simp [atPt, val, adjust, hx, hy]
  have fixY : atPt (adjust 0 1 e (-a) d q b) (s,r) = r := by
    unfold val at hx hy
    simp [atPt, val, adjust, hx, hy]
  have diag : 1 + d⁻¹ * (-d) = 0 := by rw [mul_neg, inv_mul_cancel₀ hd]; ring
  have xx : partialX (adjust 1 0 (-f) t d q b) s r = 0 := by
    simp only [partialX, adjust, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    change 1 + d⁻¹ * (-f * a + t * e) = 0
    rw [show -f * a + t * e = -d by rw [← det]; ring]
    exact diag
  have xy : partialY (adjust 1 0 (-f) t d q b) s r = 0 := by
    simp only [partialY, adjust, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    change d⁻¹ * (-f * t + t * f) = 0
    ring
  have yx : partialX (adjust 0 1 e (-a) d q b) s r = 0 := by
    simp only [partialX, adjust, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    change d⁻¹ * (e * a + -a * e) = 0
    ring
  have yy : partialY (adjust 0 1 e (-a) d q b) s r = 0 := by
    simp only [partialY, adjust, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    change 1 + d⁻¹ * (e * t + -a * f) = 0
    rw [show e * t + -a * f = -d by rw [← det]; ring]
    exact diag
  obtain ⟨z,hz,N,hN⟩ := p fixX fixY xx xy yx yy
  exact ⟨fun i => (z i).1, fun i => (z i).2, hz.1, hz.2, N, fun i hi =>
    recover det hd (hN i hi)⟩

end CellAverage
