import Ports

/-!
An edge-level interface to §6, after buying the initial edges, block
sides and the bases of nonprivate links. P indexes all remaining candidate pages. A page p
replaces the source abz by abx, with base ab, old apex z and new apex x.
The edge type can be any faithful representation of unordered pairs.
-/
namespace TuzaUniform.Switch

universe u v w t
variable {P : Type u} {R : Type v} {X : Type w} {E : Type t}

/-- Intersection in at least one edge. -/
def meet (s t : List E) : Prop := ∃ e ∈ s, e ∈ t

theorem meet_symm {s t : List E} (h : meet s t) : meet t s := by
  obtain ⟨e, hs, ht⟩ := h
  exact ⟨e, ht, hs⟩

/-- A root is represented only by membership of its vertices. A blue
edge lies in a unique root because the roots form a triangle packing.
Each red base has at most one endpoint in any root. -/
structure Geometry (P : Type u) (R : Type v) (X : Type w) (E : Type t) where
  edge : X → X → E
  unordered : ∀ {a b c d}, edge a b = edge c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  onRoot : R → X → Bool
  separate : ∀ {r s a b}, a ≠ b → onRoot r a = true → onRoot r b = true →
    onRoot s a = true → onRoot s b = true → r = s
  a : P → X
  b : P → X
  z : P → X
  x : P → X
  newApex : ∀ p, x p ≠ z p
  offLeft : ∀ p, x p ≠ a p
  offRight : ∀ p, x p ≠ b p
  red : ∀ p r, onRoot r (a p) = true → onRoot r (b p) = false
  leftGate : ∀ p, ∃ r, onRoot r (a p) = true ∧ onRoot r (z p) = true
  rightGate : ∀ p, ∃ r, onRoot r (b p) = true ∧ onRoot r (z p) = true
  leftSide : ∀ p, ∃ r, onRoot r (a p) = true ∧ onRoot r (x p) = true
  rightSide : ∀ p, ∃ r, onRoot r (b p) = true ∧ onRoot r (x p) = true

namespace Geometry
variable (G : Geometry P R X E)

def base (p : P) := G.edge (G.a p) (G.b p)
def sides (p : P) := [G.edge (G.a p) (G.x p), G.edge (G.b p) (G.x p)]
def edges (p : P) := G.base p :: G.sides p
def anchor (r : R) (p : P) := G.onRoot r (G.a p) || G.onRoot r (G.b p)
def removes (r : R) (p : P) := G.onRoot r (G.z p) && G.anchor r p
def adds (r : R) (p : P) := G.onRoot r (G.x p) && G.anchor r p

/-- If both gate roots gained an edge, both would contain the edge xz.
The base would then lie in the same root, contradicting its red color. -/
theorem losing_gate (p : P) : ∃ r, G.removes r p = true ∧ G.adds r p = false := by
  obtain ⟨r, ha, hz⟩ := G.leftGate p
  obtain ⟨s, hb, hw⟩ := G.rightGate p
  cases hx : G.onRoot r (G.x p) with
  | false => exact ⟨r, by simp [removes, anchor, hz, ha], by simp [adds, hx]⟩
  | true =>
    cases hy : G.onRoot s (G.x p) with
    | false => exact ⟨s, by simp [removes, anchor, hw, hb], by simp [adds, hy]⟩
    | true =>
      have he := G.separate (G.newApex p) hx hz hy hw
      subst s
      rw [G.red p r ha] at hb
      contradiction

theorem base_not_side (p q : P) : G.base p ∉ G.sides q := by
  intro h
  have blue : ∀ u v, (∃ r, G.onRoot r u = true ∧ G.onRoot r v = true) →
      G.base p ≠ G.edge u v := by
    rintro u v ⟨r, hu, hv⟩ he
    have hr := G.red p r
    rcases G.unordered he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> grind
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim (blue _ _ (G.leftSide q)) (blue _ _ (G.rightSide q))

theorem sides_meet {p q : P} (hne : G.base p ≠ G.base q)
    (hm : meet (G.edges p) (G.edges q)) : meet (G.sides p) (G.sides q) := by
  obtain ⟨e, hp, hq⟩ := hm
  rcases List.mem_cons.mp hp with he | hs
  · subst e
    exact False.elim (G.base_not_side p q ((List.mem_cons.mp hq).resolve_left hne))
  rcases List.mem_cons.mp hq with he | ht
  · subst e
    exact False.elim (G.base_not_side q p hs)
  exact ⟨e, hs, ht⟩

/-- A shared side either has equal apices, or the apices are endpoints
of the opposite bases. -/
theorem contact_shape {p q : P} (hm : meet (G.sides p) (G.sides q)) :
    G.x p = G.x q ∨
    ((G.x p = G.a q ∨ G.x p = G.b q) ∧ (G.x q = G.a p ∨ G.x q = G.b p)) := by
  obtain ⟨e, hp, hq⟩ := hm
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    have h := G.unordered (hp.symm.trans hq) <;> grind

/-- Keeping q fixed determines the apex of every meeting page on the
other base. If x(q) lies on that base, the apex must be the unique
off-root endpoint of q's base. Otherwise it must equal x(q). -/
theorem fixed_neighbor {p p' q : P} {r : R}
    (same : G.base p = G.base p') (gate : G.removes r q = true)
    (off : G.onRoot r (G.x p) = false) (off' : G.onRoot r (G.x p') = false)
    (hm : meet (G.sides p) (G.sides q)) (hm' : meet (G.sides p') (G.sides q)) :
    G.x p = G.x p' := by
  have hp := G.contact_shape hm
  have hp' := G.contact_shape hm'
  have hb := G.unordered same
  have h1 := G.offLeft p
  have h2 := G.offRight p
  have h3 := G.offLeft p'
  have h4 := G.offRight p'
  simp only [removes, anchor, Bool.and_eq_true, Bool.or_eq_true] at gate
  grind

theorem same_sides {p p' : P} (same : G.base p = G.base p') (hx : G.x p = G.x p')
    {e : E} (he : e ∈ G.sides p) : e ∈ G.sides p' := by
  have hb := G.unordered same
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at *
  grind

def gates (p : P) := [G.edge (G.a p) (G.z p), G.edge (G.b p) (G.z p)]
def Packed (ps : List P) := ps.Pairwise (fun p q => ¬meet (G.edges p) (G.edges q))

theorem self_meet (p : P) : meet (G.edges p) (G.edges p) :=
  ⟨G.base p, by simp [edges], by simp [edges]⟩

theorem packed_nodup {ps : List P} (h : G.Packed ps) : ps.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact List.Pairwise.imp (by intro p q hn he; subst q; exact hn (G.self_meet p)) h

end Geometry

/-- Either the source meets only unpaired roots, or it has an unpaired
gate and a red hinge xz. The latter alternative permits private links. -/
def Eligible (G : Geometry P R X E) (paired : R → Bool) (p : P) : Prop :=
  (∀ r, G.removes r p = true → paired r = false) ∨
  ((∃ r, G.removes r p = true ∧ paired r = false) ∧
    ∀ r, G.onRoot r (G.z p) = true → G.onRoot r (G.x p) = false)

theorem eligible_loss {G : Geometry P R X E} {paired : R → Bool} {p : P}
    (h : Eligible G paired p) :
    ∃ r, paired r = false ∧ G.removes r p = true ∧ G.adds r p = false := by
  rcases h with hall | ⟨⟨r, hg, hp⟩, hinge⟩
  · obtain ⟨r, hg, ha⟩ := G.losing_gate p
    exact ⟨r, hall r hg, hg, ha⟩
  · have hz := ((Bool.and_eq_true _ _).mp hg).1
    exact ⟨r, hp, hg, by simp [Geometry.adds, hinge r hz]⟩

/-- All candidates index pages avoiding the blocks and purchased bases.
The gate list at a root is a sublist of the originally occupied outside
edges. Different sources share no gate. The balance, positivity and room
bounds concern every edge-disjoint set of candidates, including singletons
and pairs. In the graph application they follow from admissible page
replacements and the root bounds for the unchanged private blocks. -/
structure Candidates (G : Geometry P R X E) where
  pages : List P
  allPages : ∀ p, p ∈ pages
  roots : List R
  distinct : roots.Nodup
  allRoots : ∀ r, r ∈ roots
  ports : R → Nat
  paired : R → Bool
  fixed : List P → R → Nat
  eligible : ∀ p, Eligible G paired p
  gatesAt : ∀ r, ∃ L : List E, L.length ≤ fixed [] r ∧
    ∀ p, G.removes r p = true → meet L (G.gates p)
  sameGate : ∀ p q, meet (G.gates p) (G.gates q) → G.base p = G.base q
  noNewSide : ∀ r, fixed [] r + ports r = 3 → ∀ p, G.adds r p = false
  balance : ∀ ps, G.Packed ps → ∀ r,
    fixed ps r + total ps (fun p => (G.removes r p).toNat) =
      fixed [] r + total ps (fun p => (G.adds r p).toNat)
  positive : ∀ ps, G.Packed ps → ∀ r, 1 ≤ fixed ps r
  room : ∀ ps, G.Packed ps → ∀ r, fixed ps r + ports r ≤ 3

namespace Candidates
variable {G : Geometry P R X E} (C : Candidates G)

/-- Roots processed before choosing the maximal family. -/
def early (r : R) :=
  C.paired r = false ∧ C.fixed [] r + C.ports r = 3 ∧ C.ports r ≤ 1

def fee (r : R) :=
  if C.paired r = false ∧ C.fixed [] r + C.ports r = 3 then
    if C.ports r = 0 then 3 else if C.ports r = 1 then 1 else 0
  else 0

def later (p : P) := ∀ r, C.early r → G.removes r p = false

/-- A gate selects at most one base. It is enough to charge a list of
bases with no more entries than the occupied outside edges. -/
theorem incident_bases (r : R) : ∃ B : List E, B.length ≤ C.fixed [] r ∧
    ∀ p, G.removes r p = true → G.base p ∈ B := by
  obtain ⟨L, hl, hg⟩ := C.gatesAt r
  suffices h : ∀ l : List E, ∃ b : List E, b.length ≤ l.length ∧
      ∀ p, meet l (G.gates p) → G.base p ∈ b by
    obtain ⟨b, hb, hi⟩ := h L
    exact ⟨b, Nat.le_trans hb hl, fun p hp => hi p (hg p hp)⟩
  intro l
  induction l with
  | nil => exact ⟨[], by simp [meet]⟩
  | cons e l ih =>
    obtain ⟨b, hb, hi⟩ := ih
    by_cases h : ∃ p, e ∈ G.gates p
    · obtain ⟨p, hp⟩ := h
      refine ⟨G.base p :: b, by simp [hb], ?_⟩
      rintro q ⟨d, hd, hq⟩
      rcases List.mem_cons.mp hd with he | he
      · subst d
        exact List.mem_cons.mpr (.inl (C.sameGate q p ⟨e, hq, hp⟩))
      exact List.mem_cons.mpr (.inr (hi q ⟨d, he, hq⟩))
    · refine ⟨b, by simp; omega, ?_⟩
      rintro p ⟨d, hd, hp⟩
      exact hi p ⟨d, (List.mem_cons.mp hd).resolve_left (fun he => h ⟨p, he ▸ hp⟩), hp⟩

/-- With one port and two occupied outside edges, two disjoint pages
removing those gates would leave no fixed edge at the root. -/
theorem collide {r : R} (hs : C.fixed [] r = 2) (hi : C.ports r = 1)
    {p q : P} (hp : G.removes r p = true) (hq : G.removes r q = true)
    (hne : G.base p ≠ G.base q) : meet (G.sides p) (G.sides q) := by
  apply G.sides_meet hne
  apply Classical.byContradiction
  intro hn
  have packed : G.Packed [p, q] := by simp [Geometry.Packed, hn]
  have ha := C.noNewSide r (by omega)
  have hb := C.balance _ packed r
  have hpos := C.positive _ packed r
  simp only [total_cons, total_nil, hp, hq, hs, ha, Bool.toNat_true, Bool.toNat_false] at hb
  omega

theorem apex_outside {r : R} (hs : C.fixed [] r + C.ports r = 3)
    {p : P} (hp : G.removes r p = true) : G.onRoot r (G.x p) = false := by
  have ha := C.noNewSide r hs p
  have ht := (Bool.and_eq_true _ _).mp hp
  simpa [Geometry.adds, ht.2] using ha

/-- In a list of at most two edges, two distinct members exhaust the list. -/
private theorem exhaust {l : List E} (h : l.length ≤ 2) {a b c : E}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hn : a ≠ b) : c = a ∨ c = b := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp at ha hb; grind
    | cons y ys =>
      have : ys = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      subst ys
      simp at ha hb hc
      grind

/-- One edge suffices for every candidate at an unpaired saturated
one-port root. This includes both possible orientations of the gates. -/
theorem one_purchase {r : R} (hs : C.fixed [] r = 2) (hi : C.ports r = 1) :
    ∃ L : List E, L.length ≤ 1 ∧ ∀ p, G.removes r p = true → meet L (G.edges p) := by
  by_cases anyPage : ∃ p, G.removes r p = true
  · obtain ⟨p, hp⟩ := anyPage
    by_cases two : ∃ q, G.removes r q = true ∧ G.base p ≠ G.base q
    · obtain ⟨q, hq, hne⟩ := two
      obtain ⟨e, he, hf⟩ := C.collide hs hi hp hq hne
      obtain ⟨B, hb, hbase⟩ := C.incident_bases r
      have lift : ∀ a b, G.removes r a = true → G.removes r b = true →
          G.base a ≠ G.base b → e ∈ G.sides a → ∀ w,
          G.removes r w = true → G.base a = G.base w → e ∈ G.sides w := by
        intro a b ha hb' hn ea w hw heq
        have hsat : C.fixed [] r + C.ports r = 3 := by omega
        have hm := C.collide hs hi ha hb' hn
        have hm' := C.collide hs hi hw hb' (by rw [← heq]; exact hn)
        exact G.same_sides heq (G.fixed_neighbor heq hb'
          (C.apex_outside hsat ha) (C.apex_outside hsat hw) hm hm') ea
      refine ⟨[e], by simp, ?_⟩
      intro w hw
      refine ⟨e, by simp, List.mem_cons.mpr (.inr ?_)⟩
      rcases exhaust (by omega : B.length ≤ 2) (hbase p hp) (hbase q hq)
          (hbase w hw) hne with heq | heq
      · exact lift p q hp hq hne he w hw heq.symm
      · exact lift q p hq hp (Ne.symm hne) hf w hw heq.symm
    · refine ⟨[G.base p], by simp, ?_⟩
      intro q hq
      have he : G.base p = G.base q :=
        Classical.byContradiction fun hn => two ⟨q, hq, hn⟩
      exact ⟨G.base q, by simp [he], by simp [Geometry.edges]⟩
  · exact ⟨[], by simp, fun p hp => False.elim (anyPage ⟨p, hp⟩)⟩

theorem early_purchase (r : R) : ∃ L : List E, L.length ≤ C.fee r ∧
    ∀ p, C.early r → G.removes r p = true → meet L (G.edges p) := by
  by_cases hr : C.early r
  · obtain ⟨hp, hs, hi⟩ := hr
    have h : C.ports r = 0 ∨ C.ports r = 1 := by omega
    rcases h with h | h
    · obtain ⟨b, hb, he⟩ := C.incident_bases r
      refine ⟨b, ?_, fun p _ hg => ⟨G.base p, he p hg, by simp [Geometry.edges]⟩⟩
      have h3 : C.fixed [] r = 3 := by omega
      simpa [fee, hp, h, h3] using hb
    · have h2 : C.fixed [] r = 2 := by omega
      obtain ⟨b, hb, he⟩ := C.one_purchase h2 h
      exact ⟨b, by simpa [fee, hp, h2, h] using hb, fun p _ hg => he p hg⟩
  · exact ⟨[], by simp, fun _ he => False.elim (hr he)⟩

end Candidates
end TuzaUniform.Switch
