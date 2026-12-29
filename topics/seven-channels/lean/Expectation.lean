import Sequence

/-! Interpolation of a continuation price between the 128 hidden states.
Each variable enters once, even after failure, once we multiply the
conditional expectation by the probability of the observation. -/
noncomputable section
namespace Channels
abbrev Table := Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ
def mix (x : ℝ) (f : Bool → ℝ) : ℝ := (1 - x) * f false + x * f true
def val (v : Table) (x : State) : ℝ :=
  mix x.a fun a => mix x.b fun b => mix x.c fun c => mix x.d fun d =>
    mix x.e fun e => mix x.f fun f => mix x.g fun g => ↑(v a b c d e f g)
def bit (i : Bool) : ℝ := if i then 1 else 0

theorem mix_bit (f : Bool → ℝ) (i : Bool) : mix (bit i) f = f i := by
  cases i <;> simp [bit, mix]

theorem price_bit (v : Table) (a b c d e f g : Bool) :
    val v ⟨bit a, bit b, bit c, bit d, bit e, bit f, bit g⟩ = ↑(v a b c d e f g) := by
  simp only [val, mix_bit]

theorem bounded_mix {C x : ℝ} {f : Bool → ℝ} (hx : Prob x)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C) : 0 ≤ mix x f ∧ mix x f ≤ C := by
  have l := hx.bounds.1
  have r := sub_nonneg.mpr hx.bounds.2
  unfold mix
  constructor
  · exact add_nonneg (mul_nonneg r (hf false).1) (mul_nonneg l (hf true).1)
  · calc
      _ ≤ (1-x) * C + x * C := add_le_add
        (mul_le_mul_of_nonneg_left (hf false).2 r) (mul_le_mul_of_nonneg_left (hf true).2 l)
      _ = C := by ring

theorem bounded_val (v : Table) (C : ℕ)
    (hv : ∀ a b c d e f g, v a b c d e f g ≤ 40 * C) (x : State) (hx : Legal x) :
    0 ≤ val v x ∧ val v x ≤ 40 * (C : ℝ) := by
  rcases hx with ⟨a,b,c,d,e,f,g,_⟩
  unfold val
  apply bounded_mix a
  intro i
  apply bounded_mix b
  intro j
  apply bounded_mix c
  intro k
  apply bounded_mix d
  intro l
  apply bounded_mix e
  intro m
  apply bounded_mix f
  intro n
  apply bounded_mix g
  intro o
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hv i j k l m n o⟩

def defect (v : Table) (C G : ℝ) (a b c d e f g : ℝ) : ℝ :=
  μ * a * (C + val v ⟨T g,T f,T e,T d,T c,T b,1-p⟩) +
  (1-a) * val v ⟨q,T g,T f,T e,T d,T c,T b⟩ +
  ((1-μ) * a) * val v ⟨1-p,T g,T f,T e,T d,T c,T b⟩ -
  (G + val v ⟨a,b,c,d,e,f,g⟩)

theorem fail_identity (a : ℝ) (F : Bool → ℝ) (ha : 0 < 1 - μ*a) :
    (1-μ*a) * mix (T ((1-μ)*a/(1-μ*a))) F =
      (1-a) * mix q F + (1-μ)*a * mix (1-p) F := by
  unfold mix T
  field_simp
  ring

theorem defect_zero {v : Table} {C G : ℝ} (hC : 0 < C) (x : State) (hx : Legal x)
    (hz : defect v C G x.a x.b x.c x.d x.e x.f x.g = 0) :
    chance x * (1 + val v (ranked x) / C) + (1 - chance x) * (val v (failure x) / C) =
      G / C + val v x / C := by
  have hf : (1 - chance x) * val v (failure x) =
      (1-x.a) * val v ⟨q,T x.g,T x.f,T x.e,T x.d,T x.c,T x.b⟩ +
      (1-μ)*x.a * val v ⟨1-p,T x.g,T x.f,T x.e,T x.d,T x.c,T x.b⟩ := by
    unfold val failure chance
    apply fail_identity
    exact sub_pos.mpr hx.prob.2
  rw [← mul_div_assoc, hf]
  unfold defect at hz
  unfold ranked chance
  field_simp
  linarith only [hz]

def Flat (f : ℝ → ℝ) := ∀ x, f x = mix x (fun i => f (bit i))

variable {f g : ℝ → ℝ}

theorem flat_const (c : ℝ) : Flat (fun _ => c) := by
  intro x
  unfold mix
  ring

theorem flat_id : Flat (fun x => x) := by
  intro x
  simp [mix, bit]

theorem flat_T : Flat T := by
  intro x
  simp [mix, bit, T]
  ring

theorem flat_add (hf : Flat f) (hg : Flat g) : Flat (fun x => f x + g x) := by
  intro x
  dsimp only
  rw [hf x, hg x]
  unfold mix
  ring

theorem flat_sub (hf : Flat f) (hg : Flat g) : Flat (fun x => f x - g x) := by
  intro x
  dsimp only
  rw [hf x, hg x]
  unfold mix
  ring

theorem flat_scale (c : ℝ) (hf : Flat f) : Flat (fun x => c * f x) := by
  intro x
  dsimp only
  rw [hf x]
  unfold mix
  ring

theorem flat_times (hf : Flat f) (c : ℝ) : Flat (fun x => f x * c) := by
  simpa only [mul_comm c] using flat_scale c hf

theorem flat_mix (hf : Flat f) (v : Bool → ℝ) : Flat (fun x => mix (f x) v) := by
  intro x
  dsimp only
  rw [hf x]
  unfold mix
  ring

theorem flat_inside (c : ℝ) {v : ℝ → Bool → ℝ}
    (h : ∀ i, Flat (fun x => v x i)) : Flat (fun x => mix c (v x)) := by
  exact flat_add (flat_scale (1-c) (h false)) (flat_scale c (h true))

theorem extend_zero (f : ℝ → ℝ) (hf : Flat f)
    (h : ∀ i, f (bit i) = 0) (x : ℝ) : f x = 0 := by
  rw [hf x]
  simp only [mix,h,mul_zero,zero_add]

end Channels
end
