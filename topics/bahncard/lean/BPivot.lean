import BRoot

/-! Active lengths at a tie. Take the shortest minimizing interval,
since it is the limit along strictly increasing thresholds on the right. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ}

def Increasing (f : Fn) (r : ℝ) :=
  ∀ x y, 0 ≤ x → x < y → y ≤ r → f x < f y

structure Pivot (m : Market) (f : Fn) (t a : ℝ) : Prop extends Cut m f t a where
  fast : m.p ≤ f t - f (t-1) → 0 ≤ t-a

lemma pivot_exists (m : Market) (hf : Law f) (ht : 0 ≤ t) :
    ∃ a, Pivot m f t a := by
  rcases lt_or_ge (f t-f (t-1)) m.p with less|ge
  · exact ⟨1,cut_one less.le,fun e => (less.not_ge e).elim⟩
  have lb : f (max 0 (t-1)) ≤ f t-m.p := by
    rcases le_total 0 (t-1) with e|e
    · rw [max_eq_right e]
      linarith
    · rw [max_eq_left e]
      linarith [hf.nn (t-1),hf.at0]
  obtain ⟨x,hx,xt,eq,_⟩ := first_level (max_le ht (by linarith : t-1 ≤ t)) (near_all hf.cont)
    lb (by linarith [m.pp])
  have e : f t-f (t-(t-x)) = m.p := by rw [sub_sub_cancel,eq]; ring
  exact ⟨t-x,⟨by linarith,by linarith [le_max_right 0 (t-1)],fun _ => e.ge,e.le⟩,
    fun _ => by linarith [le_max_left 0 (t-1)]⟩

lemma Cut.slow (ha : Cut m f t a) (hf : Law f) (lt : f t-f (t-1) < m.p) : a = 1 := by
  rcases ha.le.eq_or_lt with e|e
  · exact e
  linarith [ha.left e,hf.mono (show t-1 ≤ t-a by linarith)]

lemma Cut.after (ha : Cut m f s a) (hf : Law f) (lt : f s < f t)
    (hb : Cut m f t b) (ge : m.p ≤ f s - f (s-1)) : s-a < t-b := by
  exact lt_of_not_ge fun ne => by linarith [gap_eq ha ge,hb.right,hf.mono ne]

lemma Pivot.close (P : Pivot m f s a) (hf : Law f) (inc : Increasing f r)
    (hs : 0 ≤ s) (sr : s < r) (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, s < t → t ≤ s+d → ∀ b,
      Cut m f t b → a-e ≤ b ∧ b ≤ a+e := by
  rcases lt_or_ge (f s - f (s-1)) m.p with slow|fast
  · obtain ⟨d,hd,c⟩ := hf.cont s ((m.p-(f s-f (s-1)))/2) (by linarith)
    refine ⟨d,hd,?_⟩
    intro t st td b Q
    have lt : f t-f (t-1) < m.p := by
      linarith [(c t (by linarith) td).2,hf.mono (sub_le_sub_right st.le 1)]
    rw [P.slow hf slow,Q.slow hf lt]
    constructor <;> linarith
  let x := min (s-a+e) s
  have ux : s-a < x := lt_min (by linarith) (by linarith [P.pos])
  have xs : x ≤ s := min_le_right _ _
  have gt := inc _ _ (P.fast fast) ux (xs.trans sr.le)
  obtain ⟨d,hd,c⟩ := hf.cont s ((f x-f (s-a))/2) (by linarith)
  refine ⟨min d (min e (r-s)),lt_min hd (lt_min he (by linarith)),?_⟩
  intro t st td b Q
  have l := le_min_iff.mp (show t-s ≤ min d (min e (r-s)) by linarith)
  have l' := le_min_iff.mp l.2
  have past := P.after hf (inc s t hs st (by linarith [l'.2])) Q fast
  refine ⟨?_,by linarith [l'.1]⟩
  rcases Q.le.eq_or_lt with eq|eq
  · linarith [P.le]
  have tc := (c t (by linarith) (by linarith [l.1])).2
  have tb : t-b < x := lt_of_not_ge fun ne => by
    linarith [Q.left eq,gap_eq P.toCut fast,hf.mono ne]
  have xe : x ≤ s-a+e := min_le_left _ _
  linarith

lemma Pivot.late_slow (P : Pivot m f t a) (inc : Increasing f r)
    (tr : t ≤ r) (ht : 1 ≤ t) (le : f t-f (t-1) ≤ m.p) : a = 1 := by
  rcases P.le.eq_or_lt with e|e
  · exact e
  have gt := inc (t-1) (t-a) (by linarith) (by linarith) (by linarith [P.nn])
  linarith [P.left e]

lemma Pivot.invert (P : Pivot m f t a) (inc : Increasing f r)
    (tr : t ≤ r) (fast : m.p ≤ f t - f (t-1)) (v : ℝ) :
    (∃ u, 0 ≤ u ∧ u < t ∧ f u = f t - m.p ∧ Rate f t (v/(t-u))) ↔ Rate f t (v/a) := by
  have ht := P.fast fast
  have lt : t-a < t := by linarith [P.pos]
  have e := gap_eq P.toCut fast
  constructor
  · rintro ⟨u,hu,ut,eq,der⟩
    have ident : u = t-a := by
      rcases lt_trichotomy u (t-a) with h|h|h
      · linarith [inc _ _ hu h (lt.le.trans tr)]
      · exact h
      · linarith [inc _ _ ht h (ut.le.trans tr)]
    rwa [ident,sub_sub_cancel] at der
  · intro der
    exact ⟨t-a,ht,lt,by linarith,by rwa [sub_sub_cancel]⟩

lemma Pivot.system (P : Pivot m f t a) (hf : Law f) (inc : Increasing f r)
    (tr : t ≤ r) (l : ℝ) : SystemAt m l f t ↔ Rate f t (speed m l f t a/a) := by
  unfold SystemAt
  rcases lt_or_ge t 1 with early|late
  · rw [ite_eq_left early]
    have z := hf.zero (t-1) (by linarith)
    rcases lt_or_ge (f t) m.p with slow|fast
    · have eq := P.slow hf (by linarith)
      rw [ite_eq_left slow,eq,speed,slope,ite_eq_left early,tail,z,
        max_eq_left (by linarith [m.pl]),div_one]
      ring_nf
    have h : m.p ≤ f t-f (t-1) := by linarith
    rw [ite_eq_right fast.not_gt,P.invert inc tr h,speed,slope,ite_eq_left early,
      tail,z,max_eq_left (by linarith [m.pl])]
    rw [show m.p * l + f t + 0 - f (t-a) = m.p*(1+l) by linarith [gap_eq P.toCut h]]
  rw [ite_eq_right late.not_gt]
  rcases lt_or_ge (1-m.p) (f (t-1)) with rich|poor
  · have eq := P.late_slow inc tr late (by linarith [hf.top t])
    rw [ite_eq_left rich,eq,speed,slope,ite_eq_right late.not_gt,tail,
      max_eq_right (by linarith),div_one,drift]
    ring_nf
  rw [ite_eq_right poor.not_gt]
  rcases le_or_gt (f t-f (t-1)) m.p with slow|fast
  · have eq := P.late_slow inc tr late slow
    rw [ite_eq_left slow,eq,speed,slope,ite_eq_right late.not_gt,tail,
      max_eq_left (by linarith),div_one,drift]
    ring_nf
  rw [ite_eq_right fast.not_ge,P.invert inc tr fast.le,speed,slope,
    ite_eq_right late.not_gt,tail,max_eq_left (by linarith),drift]
  rw [show -(m.p*(1-m.b*l)) + f t + 0 - f (t-a) = m.p*m.b*l by
    linarith [gap_eq P.toCut fast.le]]

end Card
