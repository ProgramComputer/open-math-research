import RAff

/-! The box vertices suffice, even for degenerate forecast intervals. -/
noncomputable section
namespace Recharge

variable {p : Box} {d : Path} {i : ℕ}

lemma reset_allowed (hd : Allowed p d) {v : ℝ} (hv : p.lo i ≤ v ∧ v ≤ p.hi i) :
    Allowed p (reset i v d) := by
  intro j hj
  by_cases e : j = i
  · simpa [e,reset] using hv
  · simpa [reset,e] using hd j hj

lemma segment {l x u : ℝ} (hx : l ≤ x ∧ x ≤ u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*l+t*u = x := by
  rcases (hx.1.trans hx.2).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simpa using hx.1.antisymm (hx.2.trans_eq h.symm)⟩
  have q := sub_pos.mpr h
  refine ⟨(x-l)/(u-l),div_nonneg (sub_nonneg.mpr hx.1) q.le,
    (div_le_one q).mpr (sub_le_sub_right hx.2 _),?_⟩
  field_simp
  ring

def boxPart (p : Box) (i : ℕ) (d : Path) : Prop :=
  Allowed p d ∧ ∀ j, i ≤ j → j < p.n → d j = p.lo j

lemma box_probes (hi : i ≤ p.n) : ∃ l : List Path, (∀ x ∈ l, Grid p x) ∧ Probes p (boxPart p i) l := by
  induction i with
  | zero =>
    refine ⟨[p.lo],by simp [Grid.low],?_,?_⟩
    · simp only [List.forall_mem_singleton]
      exact ⟨lower_allowed p,fun _ _ _ => rfl⟩
    · intro f af a d hd
      rw [af.depends d p.lo (fun j hj => hd.2 j (Nat.zero_le _) hj)]
      exact a _ (List.mem_singleton_self _)
  | succ i ih =>
    obtain ⟨l,gl,hl,ha⟩ := ih (Nat.le_of_succ_le hi)
    let up := reset i (p.hi i)
    refine ⟨l ++ l.map up,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact gl _ h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      intro j hj
      by_cases z : j = i
      · simpa [up,reset,z] using Grid.high p i hi
      · simpa [up,reset,z] using gl y hy j hj
    · intro d h
      rcases List.mem_append.mp h with h|h
      · exact ⟨(hl d h).1,fun j hj => (hl d h).2 j (by omega)⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      refine ⟨reset_allowed (hl x hx).1 ⟨p.bounds i hi,le_rfl⟩,?_⟩
      intro j hj h'
      simp [up,reset,show j ≠ i by omega,(hl x hx).2 j (by omega) h']
    · intro f af a d hd
      let x := reset i (p.lo i) d
      have hx : boxPart p i x := by
        refine ⟨reset_allowed hd.1 ⟨le_rfl,p.bounds i hi⟩,?_⟩
        intro j hj h'
        rcases hj.eq_or_lt with rfl|h
        · simp [x,reset]
        · simp [x,reset,h.ne',hd.2 j h h']
      have b := ha f af (fun y hy => a _ (List.mem_append_left _ hy)) x hx
      have c := ha _ (af.resetAt i (p.hi i)) (fun y hy =>
        a _ (List.mem_append_right _ (List.mem_map_of_mem hy))) x hx
      obtain ⟨t,ht,ht',e⟩ := segment (hd.1 i hi)
      have k : mix x (up x) t = d := by
        funext j
        by_cases z : j = i
        · simpa [mix,x,up,reset,z] using e
        · simp [mix,x,up,reset,z,mix_same]
      have s := af.interp x (up x) t
      rw [k] at s
      exact s.le.trans ((mix_mono ht ht' b c).trans_eq (mix_same 0 t))

lemma box_cell (p : Box) : Cell p (Allowed p) := by
  obtain ⟨l,gl,hl,h⟩ := box_probes (le_refl p.n)
  exact ⟨allowed_conv p,l,gl,fun x hx => (hl x hx).1,fun f af k d hd =>
    h f af k d ⟨hd,fun j hj h' => False.elim ((Nat.not_lt_of_le hj) h')⟩⟩

end Recharge
