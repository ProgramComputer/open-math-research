import BQuestion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-! Elementary interval arguments used for the scalar evolution. -/
noncomputable section
namespace Card
variable {x y z a b u v e : ℝ} {f g : Fn}

lemma Law.nn (F : Law f) (t : ℝ) : 0 ≤ f t := by
  rw [← F.zero (min t 0) (min_le_right _ _)]
  exact F.mono (min_le_left _ _)

lemma Law.at0 (F : Law f) : f 0 = 0 := F.zero 0 le_rfl

lemma Market.pn (m : Market) : 0 ≤ m.p := m.pp.le
lemma Market.bn (m : Market) : 0 ≤ m.b := m.bp.le

/-- Prove an interval relation by joining smaller intervals. -/
lemma pieces (h : a ≤ b) (P : ℝ → ℝ → Prop)
    (join : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z)
    (small : ∀ x, a ≤ x → x ≤ b → ∃ d : ℝ, 0 < d ∧ ∀ u v,
       a ≤ u → u ≤ v → v ≤ b → x-d ≤ u → v ≤ x+d → P u v) :
    P a b := by
  let S := {x : ℝ | a ≤ x ∧ x ≤ b ∧ P a x}
  obtain ⟨d, hd, ha⟩ := small a le_rfl h
  have aa : a ∈ S := ⟨le_rfl, h, ha a a le_rfl le_rfl h (by linarith) (by linarith)⟩
  have bd : BddAbove S := ⟨b, fun _ hx => hx.2.1⟩
  let t := sSup S
  have at' : a ≤ t := le_csSup bd aa
  have tb : t ≤ b := csSup_le ⟨_,aa⟩ (fun _ hx => hx.2.1)
  obtain ⟨r, hr, hs⟩ := small t at' tb
  obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup (s := S) ⟨_,aa⟩
    (show t-r < t by linarith)
  have ut : u ≤ t := le_csSup bd hu
  have ext : ∀ v, t ≤ v → v ≤ b → v ≤ t+r → P a v :=
    fun v hv hb hv' => join a u v le_rfl hu.1 (ut.trans hv) hb hu.2.2
      (hs u v hu.1 (ut.trans hv) hb htu.le hv')
  rcases le_total b (t+r) with hb|hb
  · exact ext _ tb le_rfl hb
  · have ht : t+r ∈ S := ⟨by linarith, hb, ext _ (by linarith) hb le_rfl⟩
    have : t+r ≤ t := le_csSup bd ht
    linarith

def NearOn (f : Fn) (a b : ℝ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ y, a ≤ y → y ≤ b → x-d ≤ y → y ≤ x+d → f x - ε ≤ f y ∧ f y ≤ f x + ε

lemma near_all (h : ∀ x, ContinuousAtR f x) : NearOn f a b := by
  intro x _ _ ε he
  obtain ⟨d,hd,hu⟩ := h x ε he
  exact ⟨d,hd,fun y _ _ => hu y⟩

lemma peak_on (h : a ≤ b) (hf : NearOn f a b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ ∀ v, a ≤ v → v ≤ b → f v ≤ f u := by
  by_contra hno
  have win : ∀ x, a ≤ x → x ≤ b → ∃ y, a ≤ y ∧ y ≤ b ∧ f x < f y := by
    intro x ha hb
    by_contra hneg
    exact hno ⟨x, ha, hb, fun y ya yb => le_of_not_gt fun h' => hneg ⟨y,ya,yb,h'⟩⟩
  let P := fun u v => ∃ y, a ≤ y ∧ y ≤ b ∧ ∀ t, u ≤ t → t ≤ v → f t ≤ f y
  suffices P a b from hno this
  apply pieces h
  · rintro u v w _ _ _ _ ⟨x,hx,hx',ux⟩ ⟨y,hy,hy',uy⟩
    rcases le_total (f x) (f y) with hxy|hxy
    · exact ⟨y,hy,hy',fun t ht ht' => (le_total t v).elim
        (fun l => (ux t ht l).trans hxy) (fun r => uy t r ht')⟩
    · exact ⟨x,hx,hx',fun t ht ht' => (le_total t v).elim
        (ux t ht) (fun r => (uy t r ht').trans hxy)⟩
  · intro x ha hb
    obtain ⟨y, ya, yb, hxy⟩ := win x ha hb
    obtain ⟨d,hd,ht⟩ := hf x ha hb _ (sub_pos.mpr hxy)
    refine ⟨d,hd,fun u v au _ vb lo hi => ⟨y,ya,yb,?_⟩⟩
    intro t ut tv
    have := (ht t (au.trans ut) (tv.trans vb) (lo.trans ut) (tv.trans hi)).2
    linarith

lemma first_level (h : a ≤ b) (hf : NearOn f a b) (ha : f a ≤ z) (hb : z ≤ f b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f t = z ∧ ∀ u, a ≤ u → u < t → f u < z := by
  let S := {t | a ≤ t ∧ t ≤ b ∧ z ≤ f t}
  have bn : b ∈ S := ⟨h,le_rfl,hb⟩
  have bd : BddBelow S := ⟨a,fun _ h' => h'.1⟩
  let t := sInf S
  have at' : a ≤ t := le_csInf ⟨b,bn⟩ (fun _ h' => h'.1)
  have tb : t ≤ b := csInf_le bd bn
  have early : ∀ u, a ≤ u → u < t → f u < z := by
    intro u hu ut
    exact lt_of_not_ge fun ne =>
      ut.not_ge (csInf_le bd (show u ∈ S from ⟨hu,ut.le.trans tb,ne⟩))
  refine ⟨t, at', tb, le_antisymm ?_ ?_, early⟩
  · rcases at'.eq_or_lt with h' | h'
    · exact h' ▸ ha
    apply le_of_forall_sub_le
    intro ε he
    obtain ⟨d,hd,hc⟩ := hf t at' tb ε he
    let u := max a (t-d)
    have hu : a ≤ u := le_max_left _ _
    have ut : u < t := max_lt h' (by linarith)
    exact (hc u hu (ut.le.trans tb) (le_max_right _ _) (by linarith)).1.trans
      (early _ hu ut).le
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨d,hd,hc⟩ := hf t at' tb ε he
    obtain ⟨u,hu,ut⟩ := exists_lt_of_csInf_lt (s := S) ⟨_,bn⟩
      (show t < t+d by linarith)
    have tu : t ≤ u := csInf_le bd hu
    exact hu.2.2.trans (hc u hu.1 hu.2.1 (by linarith) ut.le).2

end Card
