import PageGeometry

/-!
The maximal family, simultaneous subsets and residual cover in §6.
The graph-specific hypotheses are bundled as Candidates, InitialCover
and FaceInputs. The main theorem is Candidates.residual_cover.
-/
namespace TuzaUniform.Switch

universe u v w t s
variable {P : Type u} {R : Type v} {X : Type w} {E : Type t} {T : Type s}

/-- T indexes the triangles to cover. In the graph application use
membership in their edge sets for contains. The first purchase has cost
at most base - offset. Any missed triangle is a candidate page. -/
structure InitialCover (G : Geometry P R X E) (contains : T → E → Prop)
    (t offset base : Nat) where
  first : List E
  cost : first.length + offset ≤ base
  misses : ∀ tri, (¬∃ e ∈ first, contains tri e) → ∃ p, ∀ e ∈ G.edges p, contains tri e
  minimum : ∀ L : List E, (∀ tri, ∃ e ∈ L, contains tri e) → t ≤ L.length

private theorem selected_sum (xs : List P) (bits : P → Bool) (f : P → Bool) :
    total xs (selected bits f) = total (xs.filter bits) (fun x => (f x).toNat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, List.filter_cons, ih]
    cases h : bits x <;> simp [selected, h]

private theorem subset_sum (xs : List P) (bits : {p // p ∈ xs} → Bool) (f : P → Bool) :
    total xs.attach (selected bits (fun p => f p.val)) =
    total ((xs.attach.filter bits).map Subtype.val) (fun p => (f p).toNat) := by
  rw [selected_sum]
  simp [total]

private theorem attach_map (xs : List P) : xs.attach.map Subtype.val = xs :=
  List.unattach_attach

private theorem subset_mem (xs : List P) (bits : {p // p ∈ xs} → Bool) :
    ((xs.attach.filter bits).map Subtype.val).Sublist xs := by
  have h := List.Sublist.map Subtype.val (List.filter_sublist (l := xs.attach) (p := bits))
  rwa [attach_map] at h

private theorem attach_nodup {xs : List P} (h : xs.Nodup) : xs.attach.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  have hm : (xs.attach.map Subtype.val).Nodup := by rwa [attach_map]
  exact List.Pairwise.of_map Subtype.val (fun _ _ h' he => h' (congrArg Subtype.val he))
    (List.nodup_iff_pairwise_ne.mp hm)

namespace Candidates

variable {G : Geometry P R X E} (C : Candidates G)

/-- An inclusion-maximal edge-disjoint family of the remaining pages. -/
structure Maximal (F : List P) : Prop where
  packed : G.Packed F
  later : ∀ p ∈ F, C.later p
  maximal : ∀ p, C.later p → ∃ q ∈ F, meet (G.edges p) (G.edges q)

/-- Greedy insertion needs no ordering assumptions on the candidate list. -/
theorem maximal_exists : ∃ F : List P, C.Maximal F := by
  suffices h : ∀ ps : List P, ∃ F : List P,
      G.Packed F ∧ (∀ p ∈ F, C.later p) ∧
      (∀ p ∈ ps, C.later p → ∃ q ∈ F, meet (G.edges p) (G.edges q)) by
    obtain ⟨F, hf, hl, hm⟩ := h C.pages
    exact ⟨F, hf, hl, fun p => hm p (C.allPages p)⟩
  intro ps
  induction ps with
  | nil => exact ⟨[], by simp [Geometry.Packed]⟩
  | cons p ps ih =>
    obtain ⟨F, hf, hl, hm⟩ := ih
    by_cases h : C.later p ∧ ∀ q ∈ F, ¬meet (G.edges p) (G.edges q)
    · refine ⟨p :: F, List.pairwise_cons.mpr ⟨h.2, hf⟩, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with he | he
        · exact he ▸ h.1
        exact hl q he
      · intro q hq hs
        rcases List.mem_cons.mp hq with he | he
        · subst q
          exact ⟨p, by simp, G.self_meet p⟩
        obtain ⟨z, hz, hi⟩ := hm q he hs
        exact ⟨z, by simp [hz], hi⟩
    · refine ⟨F, hf, hl, ?_⟩
      intro q hq hs
      rcases List.mem_cons.mp hq with he | he
      · subst q
        apply Classical.byContradiction
        intro hn
        exact h ⟨hs, fun z hz hit => hn ⟨z, hz, hit⟩⟩
      exact hm q he hs

/-- Buy the single-root lists, then all three edges of each member of F.
Membership, coverage and length are checked before any duplicate removal. -/
theorem patch {F : List P} (hF : C.Maximal F) :
    ∃ L : List E, L.length ≤ total C.roots C.fee + 3 * F.length ∧
      ∀ p, meet L (G.edges p) := by
  let get := fun r => Classical.choose (C.early_purchase r)
  have cheap : (C.roots.flatMap get).length ≤ total C.roots C.fee := by
    rw [List.length_flatMap]
    exact total_mono (f := fun r => (get r).length)
      (fun r _ => (Classical.choose_spec (C.early_purchase r)).1)
  have finalPrice : (F.flatMap G.edges).length = 3 * F.length := by
    rw [List.length_flatMap]
    exact total_const F 3
  refine ⟨C.roots.flatMap get ++ F.flatMap G.edges, ?_, ?_⟩
  · rw [List.length_append, finalPrice]; omega
  · intro p
    by_cases hl : C.later p
    · obtain ⟨q, hq, e, he, hf⟩ := hF.maximal p hl
      have hm : e ∈ F.flatMap G.edges := List.mem_flatMap.mpr ⟨q, hq, hf⟩
      exact ⟨e, List.mem_append.mpr (.inr hm), he⟩
    · have hEarly : ∃ r, C.early r ∧ G.removes r p = true := by
        apply Classical.byContradiction
        intro hn
        exact hl fun r hr => Bool.eq_false_iff.mpr fun hg => hn ⟨r, hr, hg⟩
      obtain ⟨r, hr, hg⟩ := hEarly
      obtain ⟨e, he, hf⟩ := (Classical.choose_spec (C.early_purchase r)).2 p hr hg
      have hm : e ∈ C.roots.flatMap get := List.mem_flatMap.mpr ⟨r, C.allRoots r, he⟩
      exact ⟨e, List.mem_append.mpr (.inl hm), hf⟩

/-- Given an initial cover missing only candidates, add the patch. -/
theorem preliminary {F : List P} (hF : C.Maximal F)
    {contains : T → E → Prop} {t offset base : Nat}
    (start : InitialCover G contains t offset base) :
    t + offset ≤ base + total C.roots C.fee + 3 * F.length := by
  obtain ⟨L, hl, hits⟩ := C.patch hF
  have covers : ∀ tri, ∃ e ∈ start.first ++ L, contains tri e := by
    intro tri
    by_cases h : ∃ e ∈ start.first, contains tri e
    · obtain ⟨e, he, ht⟩ := h
      exact ⟨e, List.mem_append.mpr (.inl he), ht⟩
    obtain ⟨p, hp⟩ := start.misses tri h
    obtain ⟨e, he, ht⟩ := hits p
    exact ⟨e, List.mem_append.mpr (.inr he), hp e ht⟩
  have h := start.minimum _ covers
  rw [List.length_append] at h
  have := start.cost
  omega

/-- Convert the tagged pages in F to a finite switch system. The
after-state is taken from the actual sublist selected by the bits. -/
def replacements {F : List P} (hF : C.Maximal F) : Replacements {p // p ∈ F} R where
  pages := F.attach
  nodup := attach_nodup (G.packed_nodup hF.packed)
  allPages := List.mem_attach F
  paired := C.paired
  ports := C.ports
  before := C.fixed []
  after bits := C.fixed ((F.attach.filter bits).map Subtype.val)
  loss r p := G.removes r p.val && !G.adds r p.val
  gain r p := G.adds r p.val && !G.removes r p.val
  disjoint := by
    intro r p h
    simp at h
    simp [h]
  balance := by
    intro bits r
    apply net_balance F.attach bits (fun p => G.removes r p.val) (fun p => G.adds r p.val)
    rw [subset_sum _ _ (G.removes r), subset_sum _ _ (G.adds r)]
    exact C.balance _ (List.Pairwise.sublist (subset_mem F bits) hF.packed) r
  positive bits := C.positive _ (List.Pairwise.sublist (subset_mem F bits) hF.packed)
  room bits := C.room _ (List.Pairwise.sublist (subset_mem F bits) hF.packed)
  excluded := by
    intro r hp hs hi p
    simp [hF.later p.val p.property r ⟨hp, hs, hi⟩]
  witness := by
    intro p
    obtain ⟨r, hp, hr, ht⟩ := eligible_loss (C.eligible p.val)
    exact ⟨r, hp, by simp [hr, ht]⟩

/-- The score comparison is required for the unchanged blocks after
every disjoint page replacement. The complementary outcomes may vary. -/
structure FaceInputs (score J : Nat) : Prop where
  count : total C.roots C.ports = 4 * J
  coupled : ∀ ps, G.Packed ps →
    Nonempty (Complementary C.roots C.paired C.ports (C.fixed ps) score)

/-- A patch for all candidate pages, prior to buying the two sides
of each private block. -/
theorem patch_bound {score J : Nat} (faces : C.FaceInputs score J) :
    ∃ L : List E, L.length ≤ 2 * (score - 4 * J) ∧ ∀ p, meet L (G.edges p) := by
  obtain ⟨F, hF⟩ := C.maximal_exists
  obtain ⟨L, hl, hits⟩ := C.patch hF
  have hh : (C.replacements hF).CoverInputs C.roots score J 0 L.length := by
    refine ⟨C.distinct, C.allRoots, faces.count, fun bits =>
      faces.coupled _ (List.Pairwise.sublist (subset_mem F bits) hF.packed), ?_⟩
    rw [Nat.zero_add]
    rw [← show F.attach.length = F.length from List.length_attach] at hl
    exact hl
  obtain ⟨c, n, hs, hc, _⟩ := (C.replacements hF).cover_slack hh
  exact ⟨L, by omega, hits⟩

theorem cover_inputs {F : List P} (hF : C.Maximal F)
    {contains : T → E → Prop} {t offset base score J : Nat}
    (start : InitialCover G contains t offset base) (faces : C.FaceInputs score J) :
    (C.replacements hF).CoverInputs C.roots score J base (t + offset) where
  distinct := C.distinct
  allRoots := C.allRoots
  portCount := faces.count
  faces bits := faces.coupled _ (List.Pairwise.sublist (subset_mem F bits) hF.packed)
  covers := by
    have ht := C.preliminary hF start
    rw [← List.length_attach] at ht
    exact ht

/-- Unpaired saturated roots with zero ports. -/
def fullZero (r : R) : Nat :=
  if C.paired r = false ∧ C.fixed [] r = 3 ∧ C.ports r = 0 then 1 else 0

/-- The residual inequality and slack from §6. In the triangle
application, offset = p, base = 3(a+m) + 2J + u for the original purchase. Buying only
nonprivate link bases subtracts v from that base. The score is 2v+2cᵤ+3c₃.
The graph-specific realization of the inputs remains a separate step. -/
theorem residual_cover {contains : T → E → Prop} {t offset base score J : Nat}
    (start : InitialCover G contains t offset base) (faces : C.FaceInputs score J) :
    ∃ F, C.Maximal F ∧ ∃ cTwice N : Nat,
      cTwice + 4 * J = score ∧ N + (t + offset) = base + 2 * cTwice ∧
      F.length + 9 * total C.roots C.fullZero ≤ 3 * N := by
  obtain ⟨F, hF⟩ := C.maximal_exists
  obtain ⟨c, n, hs, hc, hn⟩ := (C.replacements hF).cover_slack (C.cover_inputs hF start faces)
  refine ⟨F, hF, c, n, hs, hc, ?_⟩
  rw [← List.length_attach]
  exact hn

end Candidates
end TuzaUniform.Switch
