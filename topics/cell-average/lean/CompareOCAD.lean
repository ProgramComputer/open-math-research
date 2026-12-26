import OriginalOCAD
import CellTrace

/-!
Compare the independent monomial-list statement with the table-functional
formulation. This proves equivalence of statements, without assuming either.
-/
namespace OriginalOCAD

noncomputable section

variable {k : ℕ} {θ : ℝ} {p : Poly}

/-! ### Polynomial representations -/

/-- Pair a finite monomial list with any table of values. -/
def encode (l : Poly) : CellAverage.Poly :=
  fun w => (l.map fun t => t.c * w t.i t.j).sum

theorem encode_cons (s : Term) (l : Poly) (w : CellAverage.Table) :
    encode (s :: l) w = s.c * w s.i s.j + encode l w := by
  simp only [encode, List.map_cons, List.sum_cons]

theorem bounded_cons (s : Term) (l : Poly) :
    Bounded k (s :: l) ↔ s.i + s.j ≤ k ∧ Bounded k l := by
  simp [Bounded]

theorem Bounded.degree (h : Bounded k p) : CellAverage.Degree k (encode p) := by
  induction p with
  | nil => exact .zero
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := (bounded_cons s l).mp h
    exact .step s.i s.j s.c hs (ih hl)

theorem represent {f : CellAverage.Poly} (h : CellAverage.Degree k f) :
    ∃ l : Poly, Bounded k l ∧ encode l = f := by
  induction h with
  | zero => exact ⟨[], by simp [Bounded], rfl⟩
  | step i j c d _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨⟨c,i,j⟩ :: l, (bounded_cons _ _).mpr ⟨d, hl⟩, rfl⟩

theorem val_encode (l : Poly) (x y : ℝ) :
    CellAverage.val (encode l) x y = eval l x y := by
  simp only [eval, CellAverage.val, encode, mul_assoc]

theorem positive_encode (h : Bounded k p) :
    CellAverage.positive k (encode p) ↔ Admissible k p := by
  simp only [CellAverage.positive, CellAverage.Nonnegative, Admissible, val_encode,
    h.degree, h, true_and]

private theorem encode_term_product (s : Term) (l : Poly) (w : CellAverage.Table) :
    encode (l.map fun t => ⟨s.c * t.c, s.i + t.i, s.j + t.j⟩) w =
      s.c * encode l (fun i j => w (s.i + i) (s.j + j)) := by
  induction l with
  | nil => simp [encode]
  | cons t l ih =>
    simp only [List.map_cons, encode_cons, ih, mul_add, mul_assoc]

private theorem encode_product (l m : Poly) (w : CellAverage.Table) :
    encode (l.flatMap fun s => m.map fun t =>
      ⟨s.c * t.c, s.i + t.i, s.j + t.j⟩) w =
      encode l (fun i j => encode m (fun r s => w (i + r) (j + s))) := by
  have append (a b : Poly) : encode (a ++ b) w = encode a w + encode b w := by
    simp only [encode, List.map_append, List.sum_append]
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, append, encode_term_product, ih, encode_cons]

theorem encode_square (l : Poly) :
    encode (square l) = CellAverage.square (encode l) :=
  funext (encode_product l l)

/-- The expanded list has bounded total degree even before collecting terms. -/
theorem Bounded.square (h : Bounded (k/2) p) : Bounded k (OriginalOCAD.square p) := by
  intro t ht
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have a := h s hs
  have b := h r hr
  dsimp
  omega

theorem square_admissible (h : Bounded (k/2) p) : Admissible k (square p) := by
  apply (positive_encode (h.square (k := k))).mp
  rw [encode_square]
  exact CellAverage.Degree.positiveSquare h.degree

/-! ### Cell and boundary integrals -/

theorem mean_eq (n : ℕ) : mean n = CellAverage.moment n := by
  rw [mean, pow_succ, CellAverage.moment, CellAverage.endpoint_power, one_pow, div_mul_eq_div_div]
  ring

theorem area_encode (l : Poly) : CellAverage.area (encode l) = cell l := by
  simp only [CellAverage.area, encode, cell, mean_eq, mul_assoc]

theorem edgeX_encode (l : Poly) :
    CellAverage.edgeX (encode l) = (vertical l (-1) + vertical l 1) / 2 := by
  induction l with
  | nil => simp [CellAverage.edgeX, encode, vertical]
  | cons s l ih =>
    unfold CellAverage.edgeX at ih ⊢
    rw [encode_cons, ih]
    simp only [vertical, List.map_cons, List.sum_cons,
      CellAverage.endpoint_power, mean_eq]
    ring

theorem edgeY_encode (l : Poly) :
    CellAverage.edgeY (encode l) = (horizontal l (-1) + horizontal l 1) / 2 := by
  induction l with
  | nil => simp [CellAverage.edgeY, encode, horizontal]
  | cons s l ih =>
    unfold CellAverage.edgeY at ih ⊢
    rw [encode_cons, ih]
    simp only [horizontal, List.map_cons, List.sum_cons,
      CellAverage.endpoint_power, mean_eq]
    ring

theorem boundary_encode (l : Poly) :
    CellAverage.boundary θ (encode l) = weight θ l := by
  rw [CellAverage.boundary, edgeX_encode, edgeY_encode, weight]

/-! ### Finite and extended quotients -/

theorem phi_finite (l : Poly) (r : ℝ) :
    phi θ l = ↑r ↔ CellAverage.boundary θ (encode l) ≠ 0 ∧
      r = CellAverage.area (encode l) / CellAverage.boundary θ (encode l) := by
  rw [boundary_encode, area_encode]
  by_cases h : weight θ l = 0
  · rw [phi, ite_eq_left h]
    simp [h]
  · rw [phi, ite_eq_right h, WithTop.coe_eq_coe, and_iff_right h, eq_comm]

theorem finite_positive (r : ℝ) :
    (↑r : WithTop ℝ) ∈ positiveValues k θ ↔
      r ∈ CellAverage.ratios θ (CellAverage.positive k) := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨encode l, (positive_encode hl.1).mpr hl, (phi_finite l r).mp h⟩
  · rintro ⟨f, hf, u⟩
    obtain ⟨l, hl, rfl⟩ := represent hf.1
    exact ⟨l, (positive_encode hl).mp hf, (phi_finite l r).mpr u⟩

theorem finite_squares (r : ℝ) :
    (↑r : WithTop ℝ) ∈ squareValues k θ ↔
      r ∈ CellAverage.ratios θ (CellAverage.squares k) := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨encode (square q), ⟨encode q, hq.degree, encode_square q⟩,
      (phi_finite (square q) r).mp h⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, u⟩
    obtain ⟨q, hq, rfl⟩ := represent hf
    rw [← encode_square] at u
    exact ⟨q, hq, (phi_finite (square q) r).mpr u⟩

/-- If a finite value is attained, its greatest lower bound property in
the extended set is equivalent to equality with the real infimum.
The boundedness hypothesis prevents using a default value for the infimum. -/
private theorem glb_iff {S : Set (WithTop ℝ)} {T : Set ℝ} {r : ℝ}
    (finite : ∀ a : ℝ, ↑a ∈ S ↔ a ∈ T) (hb : BddBelow T) (h : ↑r ∈ S) :
    IsGLB S (↑r) ↔ sInf T = r := by
  constructor
  · intro hglb
    have hleast : IsLeast T r :=
      ⟨(finite r).mp h, fun a ha =>
        WithTop.coe_le_coe.mp (hglb.1 ((finite a).mpr ha))⟩
    exact hleast.csInf_eq
  · intro hr
    apply IsLeast.isGLB
    refine ⟨h, ?_⟩
    intro v hv
    by_cases top : v = ⊤
    · exact top ▸ le_top
    obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.mp top
    exact WithTop.coe_le_coe.mpr (hr ▸ csInf_le hb ((finite a).mp hv))

private theorem ratios_bounded {S : CellAverage.Poly → Prop}
    (h : ∀ f, S f → CellAverage.positive k f) (a : -1 ≤ θ) (b : θ ≤ 1) :
    BddBelow (CellAverage.ratios θ S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, hf, _, rfl⟩
  exact div_nonneg (CellAverage.area_nonneg (h f hf))
    (CellAverage.boundary_nonneg (h f hf) a b)

/-! ### Equivalence at each degree and each admissible weight -/

theorem claim_iff (k : ℕ) (a : -1 ≤ θ) (b : θ ≤ 1) :
    CellAverage.Claim k θ ↔ AtDegree k θ := by
  have boundP : BddBelow (CellAverage.ratios θ (CellAverage.positive k)) :=
    ratios_bounded (k := k) (fun _ h => h) a b
  have boundS : BddBelow (CellAverage.ratios θ (CellAverage.squares k)) := by
    apply ratios_bounded (k := k) _ a b
    rintro _ ⟨q, hq, rfl⟩
    exact CellAverage.Degree.positiveSquare hq
  constructor
  · rintro ⟨heq, f, hf, ⟨x,y,hxy⟩, _, hne, hatt⟩
    obtain ⟨q, hq, rfl⟩ := represent hf
    let r := sInf (CellAverage.ratios θ (CellAverage.positive k))
    have hc := square_admissible (k := k) hq
    have hφ : phi θ (square q) = ↑r := by
      rw [phi_finite, encode_square]
      exact ⟨hne, hatt.symm⟩
    exact ⟨q, hq, ⟨x, y, by rwa [← val_encode]⟩, hc, r, hφ,
      (glb_iff finite_positive boundP ⟨square q, hc, hφ⟩).mpr rfl,
      (glb_iff finite_squares boundS ⟨q, hq, hφ⟩).mpr heq.symm⟩
  · rintro ⟨q, hq, ⟨x,y,hxy⟩, hc, r, hφ, hP, hS⟩
    have ep := (glb_iff finite_positive boundP (r := r) ⟨square q, hc, hφ⟩).mp hP
    have es := (glb_iff finite_squares boundS (r := r) ⟨q, hq, hφ⟩).mp hS
    have hv := (phi_finite (square q) r).mp hφ
    rw [encode_square] at hv
    exact ⟨ep.trans es.symm, encode q, hq.degree, ⟨x,y, by rwa [val_encode]⟩,
      CellAverage.Degree.positiveSquare hq.degree, hv.1, hv.2.symm.trans ep.symm⟩

theorem totalDegreeQuestion_iff :
    CellAverage.TotalDegreeQuestion ↔ Conjecture32P := by
  constructor
  · exact fun h k hk θ a b => (claim_iff k a b).mp (h k hk θ a b)
  · exact fun h k hk θ a b => (claim_iff k a b).mpr (h k hk θ a b)

end
end OriginalOCAD

#print axioms OriginalOCAD.claim_iff
#print axioms OriginalOCAD.totalDegreeQuestion_iff
