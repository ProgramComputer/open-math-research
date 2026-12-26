import RClip

/-! Finite subdivisions by affine comparisons. Keeping both cells
closed permits ties throughout the argument. -/
noncomputable section
namespace Recharge

abbrev Region := Path → Prop

inductive Split (p : Box) (P : Region → Prop) : Region → Prop
  | leaf {U} : P U → Split p P U
  | branch {U} {h : Path → ℝ} (ah : Aff p h) (rh : Preserves p h) :
      Split p P (fun x => U x ∧ h x ≤ 0) →
      Split p P (fun x => U x ∧ 0 ≤ h x) → Split p P U

variable {p : Box} {P J : Region → Prop} {U V : Region} {f g : Path → ℝ}

def Inside (V U : Region) : Prop := ∀ x, V x → U x

lemma Split.bind (s : Split p P U) (k : ∀ V, Inside V U → P V → Split p J V) :
    Split p J U := by
  induction s with
  | leaf h => exact k _ (fun _ h => h) h
  | branch ah rh _ _ l r =>
    exact .branch ah rh (l fun V hv => k V (fun x h => (hv x h).1))
      (r fun V hv => k V (fun x h => (hv x h).1))

def Form (p : Box) (U : Region) (f : Path → ℝ) : Prop :=
  ∃ a, Aff p a ∧ Preserves p a ∧ ∀ d, U d → f d = a d

lemma Form.restrict (h : Form p U f) (hv : Inside V U) : Form p V f := by
  obtain ⟨a,ha,ra,he⟩ := h
  exact ⟨a,ha,ra,fun x hx => he x (hv x hx)⟩

def PW (p : Box) (f : Path → ℝ) : Prop := ∀ U, Split p (fun V => Form p V f) U

lemma pw_const {x : ℝ} (rx : Known p x) : PW p (fun _ => x) :=
  fun _ => .leaf ⟨_,Aff.const x,fun _ _ => rx,fun _ _ => rfl⟩

lemma pw_coord {i : ℕ} (hi : i < p.n) : PW p (fun d => d i) :=
  fun _ => .leaf ⟨_,Aff.coord hi,fun _ h => h _ hi,fun _ _ => rfl⟩

lemma PW.both (hf : PW p f) (hg : PW p g) (U : Region) :
    Split p (fun V => Form p V f ∧ Form p V g) U :=
  (hf U).bind fun V _ a => (hg V).bind fun _ h b => .leaf ⟨a.restrict h,b⟩


lemma PW.add (hf : PW p f) (hg : PW p g) : PW p (fun x => f x + g x) := by
  intro U
  apply (hf.both hg U).bind
  rintro _ _ ⟨⟨a,ha,ra,hf'⟩,b,hb,rb,hg'⟩
  exact .leaf ⟨_,ha.add hb,ra.add rb,fun x h => congrArg₂ (·+·) (hf' x h) (hg' x h)⟩

lemma PW.sub (hf : PW p f) (hg : PW p g) : PW p (fun x => f x - g x) := by
  intro U
  apply (hf.both hg U).bind
  rintro _ _ ⟨⟨a,ha,ra,hf'⟩,b,hb,rb,hg'⟩
  exact .leaf ⟨_,ha.sub hb,ra.sub rb,fun x h => congrArg₂ (·-·) (hf' x h) (hg' x h)⟩

lemma PW.scale {c : ℝ} (rc : Known p c) (hf : PW p f) : PW p (fun x => c*f x) := by
  intro U
  apply (hf U).bind
  rintro _ _ ⟨a,ha,ra,h⟩
  exact .leaf ⟨_,ha.scale c,ra.scale rc,fun x hx => congrArg (c * ·) (h x hx)⟩

lemma PW.max (hf : PW p f) (hg : PW p g) : PW p (fun x => max (f x) (g x)) := by
  intro U
  apply (hf.both hg U).bind
  rintro _ _ ⟨⟨a,ha,ra,hf'⟩,b,hb,rb,hg'⟩
  apply Split.branch (ha.sub hb) (ra.sub rb)
  · refine .leaf ⟨b,hb,rb,?_⟩
    intro x hx
    dsimp only
    rw [hf' x hx.1,hg' x hx.1,max_eq_right (sub_nonpos.mp hx.2)]
  · refine .leaf ⟨a,ha,ra,?_⟩
    intro x hx
    dsimp only
    rw [hf' x hx.1,hg' x hx.1,max_eq_left (sub_nonneg.mp hx.2)]

lemma Cell.other (hu : Cell p U) (ah : Aff p f) (rh : Preserves p f) : Cell p (fun x => U x ∧ 0 ≤ f x) := by
  simpa only [neg_one_mul,neg_nonpos] using hu.clip (ah.scale (-1)) (rh.scale Known.one.neg)

def Suffices (p : Box) (U : Region) (f g : Path → ℝ) : Prop :=
  ∃ l : List Path, (∀ x ∈ l, U x ∧ Grid p x) ∧
    ∀ c : ℝ, (∀ x ∈ l, f x ≤ c*g x) → ∀ x, U x → f x ≤ c*g x

lemma Split.sufficesFor (s : Split p (fun V => Form p V f ∧ Form p V g) U)
    (hu : Cell p U) : Suffices p U f g := by
  induction s with
  | leaf h =>
    obtain ⟨⟨a,ha,_,hf⟩,b,hb,_,hg⟩ := h
    obtain ⟨l,gl,hl,hp⟩ := hu.finite
    refine ⟨l,fun x h => ⟨hl x h,gl x h⟩,?_⟩
    intro c h x hx
    rw [hf x hx,hg x hx]
    apply sub_nonpos.mp
    apply hp _ (ha.sub (hb.scale c)) _ x hx
    intro y hy
    exact sub_nonpos.mpr (by rw [← hf y (hl y hy),← hg y (hl y hy)]; exact h _ hy)
  | branch ah rh _ _ l r =>
    obtain ⟨s,hs,ls⟩ := l (hu.clip ah rh)
    obtain ⟨t,ht,rt⟩ := r (hu.other ah rh)
    refine ⟨s ++ t,?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun h => ⟨(hs x h).1.1,(hs x h).2⟩) (fun h => ⟨(ht x h).1.1,(ht x h).2⟩)
    intro c h x hx
    exact (le_total _ _).elim (fun e => ls c (fun _ hi => h _ (List.mem_append_left _ hi)) x ⟨hx,e⟩)
      (fun e => rt c (fun _ hi => h _ (List.mem_append_right _ hi)) x ⟨hx,e⟩)

end Recharge
