import ExactQuestion
import ExactBase

/-!
A diameter bound controls both coordinates. Enlarge it by right continuity
before taking a finite subcover, including for zero-diameter pieces.
In the opposite direction a square with half-side d / 4 has Euclidean
diameter at most d. The direction and swap arguments follow GaugePlane.
-/

namespace ExactGauge

private theorem enlarge {h : ℝ → ℝ} (hh : Gauge h) {d δ ε : ℝ}
    (hd : 0 ≤ d) (hdδ : d < δ) (hε : 0 < ε) :
    ∃ r : ℝ, d < r ∧ r ≤ δ ∧ h r ≤ h d + ε := by
  obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.mp (hh.2.2 d hd) ε hε
  obtain ⟨r, hrd, hr⟩ := exists_between (lt_min hdδ (lt_add_of_pos_right d hη))
  obtain ⟨hrδ, hrη⟩ := lt_min_iff.mp hr
  have hr' : dist r d < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrd)]
    linarith
  have hw := hc (Set.mem_Ici.mpr hrd.le) hr'
  rw [Real.dist_eq] at hw
  exact ⟨r, hrd, hrδ.le, by linarith [(abs_lt.mp hw).2]⟩

private theorem allowance {ι : Type} (e : ι → ℕ) (he : Function.Injective e)
    (t : Finset ι) : (∑ i ∈ t, (1 / 2 : ℝ) ^ e i) ≤ 2 := by
  have h := summable_geometric_two.sum_le_tsum (t.image e) (by intros; positivity)
  rw [tsum_geometric_two, Finset.sum_image he.injOn] at h
  exact h

theorem box_of_finite (s : Set Pt) (h : ℝ → ℝ) (hs : Kakeya s) (hh : Gauge h)
    (hf : FiniteCost s h) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → Box s h δ C := by
  classical
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C| + 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨ι, hi, U, d, hd, hdiam, hcov, hcost⟩ := hC δ hδ
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hr (i : ι) := enlarge hh (hd i).1 (hd i).2
    (show 0 < (1 / 2 : ℝ) ^ e i by positivity)
  choose r hr using hr
  have hc (i : ι) : ∃ c : Pt, (U i).Nonempty → c ∈ U i := by
    by_cases hne : (U i).Nonempty
    · exact ⟨hne.choose, fun _ => hne.choose_spec⟩
    · exact ⟨(0, 0), fun h' => (hne h').elim⟩
  choose c hc using hc
  let V (i : ι) := Metric.ball (c i) (r i)
  have hsub : s ⊆ ⋃ i, V i := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov p hp
    have hxy := hdiam i p hi (c i) (hc i ⟨p, hi⟩)
    refine Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply lt_of_le_of_lt _ (hr i).1
    refine max_le (abs_le_of_sq_le_sq ?_ (hd i).1) (abs_le_of_sq_le_sq ?_ (hd i).1)
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hxy
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hxy
  obtain ⟨t, ht⟩ := hs.1.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hsub
  refine ⟨↥t, inferInstance, fun i => c i, fun i => r i, ?_, ?_, ?_⟩
  · exact fun i => ⟨(hd i).1.trans_lt (hr i).1, (hr i).2.1⟩
  · intro p hp
    obtain ⟨i, hi, hip⟩ := Set.mem_iUnion₂.mp (ht hp)
    have hx : dist p (c i) < r i := Metric.mem_ball.mp hip
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx
    exact ⟨⟨i, hi⟩, max_le_iff.mp hx.le⟩
  · rw [Finset.sum_coe_sort t (fun i => h (r i))]
    calc
      _ ≤ ∑ i ∈ t, (h (d i) + (1 / 2 : ℝ) ^ e i) :=
        Finset.sum_le_sum fun i _ => (hr i).2.2
      _ ≤ |C| + 2 := by
        rw [Finset.sum_add_distrib]
        exact add_le_add ((hcost t).trans (le_abs_self C)) (allowance e he t)

private theorem square_diameter {x y c : Pt} {d : ℝ}
    (hx : Near x c (d / 4)) (hy : Near y c (d / 4)) :
    (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ d ^ 2 := by
  have bound {a b z : ℝ} (ha : |a - z| ≤ d / 4) (hb : |b - z| ≤ d / 4) :
      (a - b) ^ 2 ≤ (d / 2) ^ 2 := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact sq_le_sq' (by linarith) (by linarith)
  linarith only [bound hx.1 hy.1, bound hx.2 hy.2, sq_nonneg d]

theorem null_of_fine (s : Set Pt) (h : ℝ → ℝ) (hh : Gauge h)
    (hf : ∀ δ ε : ℝ, 0 < δ → 0 < ε → Fine s h δ ε) : NullCost s h := by
  intro δ ε hδ hε
  obtain ⟨ι, hi, c, d, hd, hcov, hcost⟩ := hf (δ / 2) ε (half_pos hδ) hε
  refine ⟨ι, inferInstance, fun i => {p | Near p (c i) (d i / 4)}, d, ?_, ?_, hcov, ?_⟩
  · exact fun i => ⟨(hd i).1.le, (hd i).2.trans_lt (half_lt_self hδ)⟩
  · exact fun _ _ hx _ hy => square_diameter hx hy
  · intro t
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) ?_) hcost
    intro i _ _
    exact hh.1.symm.le.trans (hh.2.1 (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (hd i).1.le) (hd i).1.le)

private theorem segment (E : Set (ℝ × ℝ)) (hT : Needle.Tracks E) (u v : ℝ)
    (hn : u ^ 2 + v ^ 2 = 1) (hle : |v| ≤ |u|) :
    ∃ p : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1 + s * u, p.2 + s * v) ∈ E := by
  have hu : u ≠ 0 := by
    intro hu
    have hv : v = 0 := by simpa [hu] using hle
    norm_num [hu, hv] at hn
  have hu1 : |u| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v]) (by norm_num)
  have hm : |v / u| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hu)).mpr hle
  obtain ⟨b, hb⟩ := hT (v / u) hm
  have hx : ∃ x : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s * u ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_total 0 u with hu0 | hu0
    · refine ⟨0, fun s hs => ?_⟩
      rw [zero_add]
      exact ⟨mul_nonneg hs.1 hu0, (mul_le_of_le_one_left hu0 hs.2).trans (le_abs_self u |>.trans hu1)⟩
    · refine ⟨1, fun s hs => ?_⟩
      constructor
      · have hu' := (abs_le.mp hu1).1
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr hu0)]
      · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.1 hu0)
  obtain ⟨x, hx⟩ := hx
  refine ⟨(x, v / u * x + b), fun s hs => ?_⟩
  have heq : v / u * x + b + s * v = v / u * (x + s * u) + b := by
    field_simp
    ring
  change (x + s * u, v / u * x + b + s * v) ∈ E
  rw [heq]
  exact hb _ (hx s hs)

private theorem all_directions (E : Set (ℝ × ℝ)) (hT : Needle.Tracks E) (u v : ℝ)
    (hn : u ^ 2 + v ^ 2 = 1) :
    ∃ p : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + s * u, p.2 + s * v) ∈ E ∪ Prod.swap '' E := by
  rcases le_total |v| |u| with h | h
  · obtain ⟨p, hp⟩ := segment E hT u v hn h
    exact ⟨p, fun s hs => Or.inl (hp s hs)⟩
  · obtain ⟨p, hp⟩ := segment E hT v u ((add_comm _ _).trans hn) h
    exact ⟨p.swap, fun s hs => Or.inr ⟨_, hp s hs, rfl⟩⟩

theorem tracks_kakeya (s : Set Pt) (hs : IsCompact s) (ht : Needle.Tracks s) :
    Kakeya (s ∪ Prod.swap '' s) :=
  ⟨hs.union (hs.image continuous_swap), all_directions s ht⟩

theorem fine_swap (s : Set Pt) (h : ℝ → ℝ) (δ C : ℝ) (hf : Fine s h δ C) :
    Fine (s ∪ Prod.swap '' s) h δ (C + C) := by
  obtain ⟨ι, hi, c, d, hd, hcov, hsum⟩ := hf
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim c (Prod.swap ∘ c), Sum.elim d d, ?_, ?_, ?_⟩
  · rintro (i | i) <;> exact hd i
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · obtain ⟨i, hpi⟩ := hcov p hp
      exact ⟨Sum.inl i, hpi⟩
    · obtain ⟨i, hqi⟩ := hcov q hq
      exact ⟨Sum.inr i, hqi.2, hqi.1⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hsum hsum

end ExactGauge
