import RBalance

/-! Unroll the battery recursion. Each linear test prices the net deficits
on a suffix of the elapsed slots and compares the result with a budget. -/
noncomputable section
namespace Recharge
variable {p : Box} {t i : ℕ} {d q x y : Path}

structure Test where
  cost : Path → ℝ
  budget : ℝ

namespace Test

def ok (z : Test) (x : Path) : Prop := z.cost x ≤ z.budget

def start (p : Box) : Test := ⟨fun _ => 0, p.B⟩
def single (p : Box) (i : ℕ) : Test := ⟨fun x => x i, p.release i⟩

/-- The three affine pieces of the net debit. -/
def grow (p : Box) (i : ℕ) (z : Test) : List Test :=
  [⟨fun x => z.cost x + x i,z.budget⟩,
   ⟨fun x => z.cost x + p.r i * x i,z.budget⟩,
   ⟨z.cost,z.budget + p.charge i⟩]

def layer (p : Box) : ℕ → List Test
  | 0 => [start p]
  | i+1 => start p :: (layer p i).flatMap (grow p i)

def checks (p : Box) : ℕ → List Test
  | 0 => []
  | i+1 => single p i :: (layer p (i+1) ++ checks p i)

lemma layer_iff (p : Box) (x : Path) (t : ℕ) (b : ℝ) :
    (∀ z ∈ layer p t, z.cost x - z.budget ≤ b) ↔ free p x t - p.B ≤ b := by
  induction t generalizing b with
  | zero => simp [layer,start,free]; constructor <;> intro h <;> linarith
  | succ i ih =>
    rw [layer, free, sub_le_iff_le_add, max_le_iff]
    simp only [List.forall_mem_cons, List.mem_flatMap, start]
    constructor
    · intro h
      refine ⟨by linarith only [h.1], ?_⟩
      have a := fun b => (ih b).mp
      have hu : free p x i - p.B ≤ b - x i := by
        apply a
        intro z hz
        have hh := h.2 (Test.mk (fun x => z.cost x + x i) z.budget)
          ⟨z,hz,by simp [grow]⟩
        dsimp at hh
        linarith only [hh]
      have hv : free p x i - p.B ≤ b - p.r i * x i := by
        apply a
        intro z hz
        have hh := h.2 (Test.mk (fun x => z.cost x + p.r i * x i) z.budget)
          ⟨z,hz,by simp [grow]⟩
        dsimp at hh
        linarith only [hh]
      have hw : free p x i - p.B ≤ b + p.charge i := by
        apply a
        intro z hz
        have hh := h.2 (Test.mk z.cost (z.budget + p.charge i))
          ⟨z,hz,by simp [grow]⟩
        dsimp at hh
        linarith only [hh]
      rw [add_comm, ← le_sub_iff_add_le]
      exact max_le (max_le (by linarith only [hu]) (by linarith only [hv]))
        (by linarith only [hw])
    · intro h
      refine ⟨by linarith only [h.1], ?_⟩
      rintro z ⟨a,ha,hz⟩
      have k := (ih (b - debit p i (x i))).mpr (by linarith only [h.2]) a ha
      simp only [grow,List.mem_cons,List.not_mem_nil,or_false] at hz
      have m := le_trans (le_max_left (x i) (p.r i * x i))
        (le_max_left _ (-p.charge i))
      have r := le_trans (le_max_right (x i) (p.r i * x i))
        (le_max_left _ (-p.charge i))
      have u := le_max_right (max (x i) (p.r i * x i)) (-p.charge i)
      unfold debit at k
      rcases hz with rfl|rfl|rfl <;> dsimp <;> linarith only [k,m,r,u]

lemma checks_iff (p : Box) (x : Path) (t : ℕ) :
    (∀ z ∈ checks p t, z.ok x) ↔
      ∀ i, i < t → x i ≤ p.release i ∧ free p x (i+1) ≤ p.B := by
  have lay : ∀ i, (∀ z ∈ layer p i, z.ok x) ↔ free p x i ≤ p.B := by
    intro i
    simpa only [ok,sub_nonpos] using layer_iff p x i 0
  induction t with
  | zero => simp [checks]
  | succ t ih =>
    rw [checks, List.forall_mem_cons,List.forall_mem_append]
    rw [lay (t+1)]
    constructor
    · intro h i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · exact ⟨h.1,h.2.1⟩
      · exact (Iff.mp ih h.2.2) i lt
    · intro h
      exact ⟨(h _ t.lt_succ_self).1,(h _ t.lt_succ_self).2,Iff.mpr ih (fun i hi => h i (by omega))⟩

lemma feasible_check : Feasible p d q ↔ (∀ i, i < p.n → 0 ≤ q i) ∧
    ∀ z ∈ checks p p.n, z.ok (fun i => d i - q i) := by
  rw [checks_iff]
  constructor
  · intro hf
    refine ⟨fun _ h => (slot_limits hf h).1,fun i h => ⟨(slot_limits hf h).2.1,?_⟩⟩
    obtain ⟨s,hs,eq⟩ := active_interval p (fun j => d j - q j) (i+1)
    exact eq.trans_le (draw_bound hf hs h)
  · rintro ⟨hn,h⟩
    let x : Path := fun j => d j - q j
    have bnd (i) (hi : i ≤ p.n) : free p x i ≤ p.B := by
      cases i with
      | zero => exact p.capacity
      | succ i => exact (h i hi).2
    refine ⟨fun t => p.B - free p x t,by simp [free], fun i hi =>
      ⟨sub_nonneg.mpr (bnd i hi),sub_le_self _ (free_nn p x i)⟩,
      fun i hi => ⟨hn i hi, (h i hi).1, ?_⟩⟩
    change p.B - free p x (i+1) ≤ p.B - free p x i - debit p i (x i)
    rw [free, sub_sub]
    exact sub_le_sub_left (le_max_right _ _) _

end Test
end Recharge
