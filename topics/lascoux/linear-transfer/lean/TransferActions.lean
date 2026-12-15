import TransferStatement
import Mathlib.Tactic.Ring

namespace Transfer
variable {K : Type} [CommSemiring K]
abbrev Table (K : Type) := Color → Row K

@[simp] theorem pin_same (σ : Color) (j : ℕ) (v : Mode) : pin σ j v j = v := by simp [pin]
theorem pin_other (σ : Color) {i j : ℕ} (h : i ≠ j) (v : Mode) : pin σ j v i = σ i := by
  simp [pin,h]
theorem pin_comm (σ : Color) {i j : ℕ} (h : i ≠ j) (v w : Mode) :
    pin (pin σ i v) j w = pin (pin σ j w) i v := by
  funext k
  by_cases g : k = i
  · subst k; simp [pin,h]
  · simp [pin,g]

def act (j : ℕ) (B : Table K) (σ : Color) : Row K :=
  match σ j with
  | .low => B σ
  | .high => shift (B σ)
  | .free => B σ + shift (B (pin σ j .high))

def scale (c : K) (B : Table K) : Table K := fun σ => wt c (B σ)

def applyForm : Form K → Table K → Table K
  | [], _ => 0
  | (c,j)::L, B => scale c (act j B) + applyForm L B

@[simp] theorem act_zero (j : ℕ) : act j (0 : Table K) = 0 := by
  funext σ i
  cases e : σ j <;> simp [act,e,shift]

theorem act_add (j : ℕ) (B C : Table K) :
    act j (B+C) = act j B + act j C := by
  funext σ i
  cases e : σ j <;> simp [act,e,shift,add_left_comm,add_comm,add_assoc]

theorem act_scale (j : ℕ) (c : K) (B : Table K) :
    act j (scale c B) = scale c (act j B) := by
  funext σ i
  cases e : σ j <;> simp [act,e,scale,wt,shift,mul_add]

theorem act_comm (j k : ℕ) (B : Table K) :
    act j (act k B) = act k (act j B) := by
  by_cases h : j = k
  · subst k; rfl
  funext σ i
  cases e : σ j <;> cases d : σ k <;>
    simp [act,e,d,pin_other σ h,pin_other σ (Ne.symm h),pin_comm σ h,shift,
      add_left_comm,add_assoc]

theorem apply_zero (L : Form K) : applyForm L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨c,j⟩
    funext σ i
    simp [applyForm,ih,scale,wt]

theorem apply_add (L : Form K) (B C : Table K) :
    applyForm L (B+C) = applyForm L B + applyForm L C := by
  induction L with
  | nil => simp [applyForm]
  | cons a l ih =>
    rcases a with ⟨c,j⟩
    funext σ i
    simp [applyForm,act_add,ih,scale,wt,mul_add,add_assoc,add_left_comm,add_comm]

theorem apply_scale (L : Form K) (c : K) (B : Table K) :
    applyForm L (scale c B) = scale c (applyForm L B) := by
  induction L with
  | nil => funext σ i; simp [applyForm,scale,wt]
  | cons a l ih =>
    rcases a with ⟨d,j⟩
    rw [applyForm,applyForm,ih,act_scale]
    funext σ i
    simp [scale,wt,mul_add,mul_left_comm]

theorem apply_act (L : Form K) (j : ℕ) (B : Table K) :
    applyForm L (act j B) = act j (applyForm L B) := by
  induction L with
  | nil => simp [applyForm]
  | cons a l ih =>
    rcases a with ⟨d,k⟩
    rw [applyForm,applyForm,ih,act_add,act_scale,act_comm k j]

theorem apply_comm (L M : Form K) (B : Table K) :
    applyForm M (applyForm L B) = applyForm L (applyForm M B) := by
  induction L with
  | nil => simp [applyForm,apply_zero]
  | cons a l ih =>
    rcases a with ⟨d,k⟩
    rw [applyForm,applyForm,apply_add,apply_scale,apply_act,ih]

def collect (s : List (K × List ℕ)) : Table K :=
  fun σ i => (s.map fun t => t.1 * word t.2 σ i).sum

theorem prefix_collect (c : K) (j : ℕ) (s : List (K × List ℕ)) :
    collect (s.map fun t => (c*t.1, j :: t.2)) = scale c (act j (collect s)) := by
  funext σ i
  induction s with
  | nil => cases h : σ j <;> simp [collect,scale,wt,act,h,shift]
  | cons a l ih =>
    simp only [collect,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases h : σ j <;> simp [scale,wt,act,h,word,shift,collect] <;> ring

theorem coeff_cons (L : Form K) (F : Forms K) :
    coeff (L :: F) = applyForm L (coeff F) := by
  induction L with
  | nil => funext σ i; simp [coeff,expand,applyForm]
  | cons a l ih =>
    rcases a with ⟨d,j⟩
    rw [applyForm,← ih]
    funext σ i
    have h := congrFun (congrFun (prefix_collect d j (expand F)) σ) i
    simp only [coeff,expand,List.flatMap_cons,List.map_append,List.sum_append,Pi.add_apply]
    exact congrArg (· + _) h

theorem coeff_perm {F G : Forms K} (h : F.Perm G) : coeff F = coeff G := by
  induction h with
  | nil => rfl
  | cons l _ ih => rw [coeff_cons,coeff_cons,ih]
  | swap L M F => simp only [coeff_cons]; exact apply_comm L M _
  | trans _ _ e g => exact e.trans g

theorem form_perm {L M : Form K} (h : L.Perm M) (F : Forms K) :
    coeff (L::F) = coeff (M::F) := by
  rw [coeff_cons,coeff_cons]
  induction h with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨d,j⟩; rw [applyForm,applyForm,ih]
  | swap t u _ =>
    rcases t with ⟨c,j⟩
    rcases u with ⟨d,k⟩
    simp only [applyForm,add_left_comm]
  | trans _ _ e g => exact e.trans g

theorem split_term (c : K) (j : ℕ) (L : Form K) (F : Forms K) (σ : Color) :
    coeff (((c,j)::L)::F) σ = wt c (act j (coeff F) σ) + coeff (L::F) σ := by
  rw [coeff_cons,applyForm,coeff_cons]
  rfl

end Transfer
