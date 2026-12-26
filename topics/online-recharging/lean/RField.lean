import RRational
import RValue

/-! Keep track of arithmetic that preserves rationality whenever all
device parameters and forecast bounds are rational. -/
noncomputable section
namespace Recharge

variable {p : Box} {x y : ℝ} {i : ℕ}

def Known (p : Box) (x : ℝ) : Prop := RationalData p → HasRat x
def Grid (p : Box) (d : Path) : Prop := ∀ i, i < p.n → Known p (d i)
def Preserves (p : Box) (f : Path → ℝ) : Prop := ∀ d, Grid p d → Known p (f d)

lemma Known.zero : Known p 0 := fun _ => ⟨0,by simp⟩
lemma Known.one : Known p 1 := fun _ => ⟨1,by simp⟩

lemma Known.add (a : Known p x) (b : Known p y) : Known p (x+y) := by
  intro h
  obtain ⟨u,rfl⟩ := a h
  obtain ⟨v,rfl⟩ := b h
  exact ⟨u+v,by simp⟩

lemma Known.sub (a : Known p x) (b : Known p y) : Known p (x-y) := by
  intro h
  obtain ⟨u,rfl⟩ := a h
  obtain ⟨v,rfl⟩ := b h
  exact ⟨u-v,by simp⟩

lemma Known.neg (a : Known p x) : Known p (-x) := by simpa using Known.zero.sub a

lemma Known.mul (a : Known p x) (b : Known p y) : Known p (x*y) := by
  intro h
  obtain ⟨u,rfl⟩ := a h
  obtain ⟨v,rfl⟩ := b h
  exact ⟨u*v,by simp⟩

lemma Known.div (a : Known p x) (b : Known p y) : Known p (x/y) := by
  intro h
  obtain ⟨u,rfl⟩ := a h
  obtain ⟨v,rfl⟩ := b h
  exact ⟨u/v,by simp⟩

lemma Known.inv (a : Known p x) : Known p x⁻¹ := by simpa using Known.one.div a

lemma Known.max (a : Known p x) (b : Known p y) : Known p (max x y) := by
  rcases le_total x y with h|h
  · exact (max_eq_right h).symm ▸ b
  · exact (max_eq_left h).symm ▸ a

lemma Grid.low (p : Box) : Grid p p.lo := fun _ hi h => h.lo _ hi
lemma Grid.high (p : Box) : Grid p p.hi := fun _ hi h => h.hi _ hi

lemma Grid.rational {d : Path} (a : Grid p d) (h : RationalData p) : RationalPath p d :=
  fun _ hi => a _ hi h

lemma known_eff (hi : i < p.n) : Known p (p.r i) := fun h => h.rate _ hi

lemma known_budget {z : Test} (hz : z ∈ Test.checks p p.n) : Known p z.budget := by
  apply Test.induction (p:=p) (fun a => Known p a.budget) _ _ _ hz
  · exact fun h => h.capacity
  · exact fun i hi h => h.release i hi
  · intro i hi a ha b hb
    simp only [Test.grow,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact ha
    · exact ha
    · exact ha.add (fun h => h.charge i hi)


lemma known_weight {z : Test} (hz : z ∈ Test.checks p p.n) : Known p z.weight := by
  apply Test.induction (p:=p) (fun a => Known p a.weight) _ _ _ hz
  · exact Known.zero
  · exact fun _ _ => Known.one
  · intro i hi a ha b hb
    simp only [Test.grow,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact ha.add Known.one
    · exact ha.add ((known_eff hi).mul Known.one)
    · exact ha

lemma Preserves.add {f g : Path → ℝ} (a : Preserves p f) (b : Preserves p g) :
    Preserves p (fun d => f d + g d) := fun d h => (a d h).add (b d h)

lemma Preserves.sub {f g : Path → ℝ} (a : Preserves p f) (b : Preserves p g) :
    Preserves p (fun d => f d - g d) := fun d h => (a d h).sub (b d h)

lemma Preserves.scale {f : Path → ℝ} (a : Preserves p f) (b : Known p x) :
    Preserves p (fun d => x * f d) := fun d h => b.mul (a d h)

end Recharge
