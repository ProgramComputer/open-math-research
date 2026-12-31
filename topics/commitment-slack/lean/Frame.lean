import TestWindow

noncomputable section
namespace AdmissionClaim
variable {m : ℕ}

/-- A row under construction. Every offline job is either in the reserved
gap or completed by the current right endpoint. Online the initial marks
persist. L and U bound the two loads in opposite directions. -/
def Frame (A : Algorithm m) (T g : ℝ) (base : List Job) (edge L U : ℝ) : Prop :=
  ∃ (xs : List Job) (s : Schedule m), Stream xs ∧ Early xs (edge+2) ∧
    Feasible xs s ∧
    (∀ e ∈ s, ∃ a, e.2 = some a ∧
      ((g ≤ a.start ∧ a.start + e.1.p ≤ g+T) ∨ a.start + e.1.p ≤ edge)) ∧
    (∀ y, pop (A.run base) y ≤ pop (A.run xs) y) ∧ L ≤ load s ∧ load (A.run xs) ≤ U

def Seed (m : ℕ) (T : ℝ) (xs : List Job) : Prop :=
  Stream xs ∧ Early xs 1 ∧ ∀ g : ℝ, 1 ≤ g → g + T ≤ 7*T →
    ∃ s : Schedule m, Feasible xs s ∧ load s = (m:ℝ)*T ∧ Inside s g (g+T) m

variable {base : List Job} {A : Algorithm m} {T g edge L U : ℝ}

lemma Seed.beginRow (A : Algorithm m) (h : Seed m T base) (g : ℝ)
    (h₁ : 1 ≤ g) (h₂ : g+T ≤ 7*T) :
    Frame A T g base 0 ((m:ℝ)*T) (load (A.run base)) := by
  obtain ⟨s,hf,hl,hi⟩ := h.2.2 g h₁ h₂
  refine ⟨base,s,h.1,h.2.1.weaken (by norm_num),hf,?_,fun _ => le_rfl,hl.ge,le_rfl⟩
  intro e he
  obtain ⟨u,hu,_,x,y⟩ := hi e he
  exact ⟨u,hu,.inl ⟨x,y⟩⟩

lemma Frame.step (h : Frame A T g base edge L U) (a b : ℝ)
    (ha : 0 ≤ a) (hle : edge ≤ a) (hab : 4 < b-a)
    (gap : 2*b-a ≤ g ∨ g+T ≤ a+1) :
    Frame A T g base (2*b-a) (L+2*(m:ℝ)*(b-a-3))
      (U+(b-a)*((m:ℝ)-pop (A.run base) b)) := by
  obtain ⟨xs,s,hx,he,hf,hi,hp,lo,up⟩ := h
  obtain ⟨ys,t,y,hy,ee,ff,ii,ll,uu,_⟩ :=
    burst A ha hab hx (he.weaken (by linarith)) m le_rfl
  refine ⟨xs++ys,s++t,hy,ee.weaken (by linarith),join hf ff ?_,?_,?_,?_,?_⟩
  · intro e se f tf
    obtain ⟨u,eu,hu⟩ := hi e se
    obtain ⟨v,fv,_,r,w⟩ := ii f tf
    unfold Compatible
    rw [eu,fv]
    intro _
    rcases hu with ⟨l,z⟩|z
    · rcases gap with d|d
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · intro e he'
    rcases List.mem_append.mp he' with d|d
    · obtain ⟨u,eu,h⟩ := hi e d
      exact ⟨u,eu,h.imp_right (fun z => by linarith)⟩
    · obtain ⟨u,eu,_,_,h⟩ := ii e d
      exact ⟨u,eu,.inr h⟩
  · exact fun z => (hp z).trans (pop_mono A xs ys hy z)
  · rw [append_load]
    exact add_le_add lo ll
  · have hnn : 0 ≤ b-a := by linarith
    have c := mul_le_mul_of_nonneg_left (cap y (A.feasible _ hy.1)) hnn
    have d := mul_le_mul_of_nonneg_left (hp b) hnn
    linarith only [c,d,uu,up]

/-- Assume the purported competitive guarantee and apply it to this row. -/
def Guarantee (A : Algorithm m) (c B : ℝ) : Prop :=
  ∀ (xs : List Job) (s : Schedule m), Stream xs → Feasible xs s →
    load s ≤ c * load (A.run xs) + B

lemma Frame.finish (h : Frame A T g base edge L U) {c B : ℝ}
    (hc : 0 ≤ c) (hc' : Guarantee A c B) : L ≤ c*U+B := by
  obtain ⟨xs,s,hx,_,hf,_,_,lo,up⟩ := h
  exact lo.trans ((hc' xs s hx hf).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left up hc) _))

end AdmissionClaim
