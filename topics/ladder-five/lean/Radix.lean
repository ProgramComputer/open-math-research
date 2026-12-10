import LadderPoly
import Mathlib.Tactic.GCongr
namespace Five.Packed
open Ladder
set_option maxHeartbeats 2000000
def half (w : ℕ) := 2^w
def base (w : ℕ) := 2^(w+1)
theorem half_pos (w : ℕ) : 0 < half w := by unfold half; positivity
theorem base_twice (w : ℕ) : base w = half w * 2 := pow_succ _ _
theorem base_pos (w : ℕ) : 0 < base w := by unfold base; positivity
def mask (w n : ℕ) := ((base w)^n - 1) / (base w - 1) * half w
theorem mask_succ (w n : ℕ) : mask w (n+1) = half w + base w * mask w n := by
  have hb : 1 < base w := by rw [base_twice]; have := half_pos w; omega
  have aux (j : ℕ) : (base w - 1) ∣ base w ^ j - 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : 1 ≤ base w ^ j := Nat.one_le_pow _ _ (base_pos _)
      rw [pow_succ, show base w ^ j * base w - 1 = (base w - 1) + (base w ^ j - 1) * base w by
        rw [Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right (base w) h; simp only [one_mul] at this; omega]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left ih _)
  have h : 1 ≤ base w ^ n := Nat.one_le_pow _ _ (base_pos _)
  unfold mask
  rw [pow_succ, show base w ^ n * base w - 1 = (base w - 1) + (base w ^ n - 1) * base w by
    rw [Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right (base w) h; simp only [one_mul] at this; omega]
  have hd := Nat.div_mul_cancel (aux n)
  set q := (base w ^ n - 1) / (base w - 1)
  rw [← hd, show base w - 1 + q * (base w - 1) * base w = (1 + base w * q) * (base w - 1) by ring,
    Nat.mul_div_cancel _ (by omega : 0 < base w - 1)]
  ring

def enc (b : ℤ) : Co → ℤ
  | [] => 0
  | a::p => a + b * enc b p
def mass : Co → ℕ
  | [] => 0
  | a::p => a.natAbs + mass p
theorem digit {w n v : ℕ} (h : v &&& mask w (n+1) = 0) :
    v % base w < half w ∧ v / base w &&& mask w n = 0 := by
  have lt : half w < base w := by rw [base_twice]; have := half_pos w; omega
  have low := congrArg (· % base w) h
  have hi := congrArg (· / base w) h
  simp only [base, Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.zero_mod, Nat.zero_div] at low hi
  rw [mask_succ] at low hi
  change v % base w &&& (half w + base w * mask w n) % base w = 0 at low
  change v / base w &&& (half w + base w * mask w n) / base w = 0 at hi
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at low
  rw [Nat.add_mul_div_left _ _ (base_pos _), Nat.div_eq_of_lt lt, zero_add] at hi
  refine ⟨?_,hi⟩
  have hh := congrArg (fun z : ℕ => z.testBit w) low
  simp [Nat.testBit_and, half] at hh
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hh
  have m := Nat.mod_lt v (base_pos w)
  have k : v % base w / 2^w < 2 := (Nat.div_lt_iff_lt_mul (half_pos w)).mpr (by
    rw [mul_comm]; exact (base_twice w) ▸ m)
  rw [Nat.mod_eq_of_lt k] at hh
  exact (Nat.div_lt_iff_lt_mul (half_pos w)).mp (show v % base w / half w < 1 by unfold half; omega) |>.trans_le (by simp)

theorem head_tail {w : ℕ} {a t : ℤ} {v : ℕ}
    (eq : a + (base w : ℤ)*t = ↑v) (small : a.natAbs < half w)
    (low : v % base w < half w) :
    a = ↑(v % base w) ∧ t = ↑(v / base w) := by
  have e : a % ↑(base w) = ↑(v % base w) := by
    rw [Int.natCast_emod, ← eq, Int.add_mul_emod_self_left]
  have hb : (base w : ℤ) = ↑(half w)*2 := by exact_mod_cast base_twice w
  have h : a = ↑(v % base w) := by
    by_cases ha : 0 ≤ a
    · rw [Int.emod_eq_of_lt ha (by omega)] at e
      exact e
    · have h1 : (a + ↑(base w)) % ↑(base w) = ↑(v % base w) := by
        simpa using (Int.add_mul_emod_self_left a (↑(base w)) 1).trans e
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      omega
  refine ⟨h, ?_⟩
  have e' : (v:ℤ) = ↑(v % base w) + ↑(base w) * (↑(v / base w) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div v (base w)).symm
  rw [h, e'] at eq
  exact mul_left_cancel₀ (by exact_mod_cast (base_pos w).ne') (add_left_cancel eq)

theorem unpack {w : ℕ} {p : Co} (sm : mass p < half w) (v n : ℕ)
    (e : enc (base w) p = ↑v) (h : v &&& mask w n = 0) (lt : v < base w ^ n) :
    nn p = true := by
  induction p generalizing v n with
  | nil => rfl
  | cons a p ih =>
    rw [mass] at sm
    rw [enc] at e
    cases n with
    | zero =>
      simp only [pow_zero] at lt
      have hv : v = 0 := by omega
      subst v
      have t := head_tail e (by omega) (by simpa using half_pos w)
      simp only [nn,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega, ih (by omega) 0 0 (by simpa using t.2) (by simp) (by simp)⟩
    | succ n =>
      obtain ⟨lo,hi⟩ := digit h
      obtain ⟨ha,hp⟩ := head_tail e (by omega) lo
      simp only [nn,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega, ih (by omega) _ n hp hi ((Nat.div_lt_iff_lt_mul (base_pos w)).mpr (by rwa [← pow_succ]))⟩

theorem enc_add (b : ℤ) (u v : Co) : enc b (add u v) = enc b u + enc b v := by
  induction u generalizing v with
  | nil => simp [enc,add]
  | cons a u ih =>
    cases v with
    | nil => simp [enc,add]
    | cons c v => simp only [add,enc,ih]; ring
theorem enc_times (a b : ℤ) (u : Co) : enc b (times a u) = a * enc b u := by
  induction u with
  | nil => simp [times,enc]
  | cons c u ih => simp only [times,List.map_cons,enc] at *; rw [ih]; ring
theorem enc_mul (b : ℤ) (u v : Co) : enc b (mul u v) = enc b u * enc b v := by
  induction u with
  | nil => simp [enc,mul]
  | cons c u ih => simp only [enc,mul,enc_add,enc_times,ih]; ring
theorem mass_add (u v : Co) : mass (add u v) ≤ mass u + mass v := by
  induction u generalizing v with
  | nil => simp [mass,add]
  | cons a u ih =>
    cases v with
    | nil => simp [mass,add]
    | cons c v =>
      simp only [add,mass]
      have := ih v
      have := Int.natAbs_add_le a c
      omega
theorem mass_times (a : ℤ) (u : Co) : mass (times a u) = a.natAbs * mass u := by
  induction u with
  | nil => simp [times,mass]
  | cons c u ih => simp only [times,List.map_cons,mass,Int.natAbs_mul,mul_add] at *; rw [ih]
theorem mass_mul (u v : Co) : mass (mul u v) ≤ mass u * mass v := by
  induction u with
  | nil => simp [mass,mul]
  | cons c u ih =>
    rw [mul, mass, add_mul]
    refine (mass_add _ _).trans ?_
    rw [mass_times, mass, Int.natAbs_zero, zero_add]
    exact Nat.add_le_add_left ih _

structure Code where
  val : ℤ
  size : ℕ

def C (i : ℤ) : Code := ⟨i,i.natAbs⟩
def Y (w : ℕ) : Code := ⟨w,1⟩
instance : Add Code := ⟨fun p q => ⟨p.val + q.val,p.size + q.size⟩⟩
instance : Mul Code := ⟨fun p q => ⟨p.val * q.val,p.size * q.size⟩⟩
instance : Sub Code := ⟨fun p q => ⟨p.val - q.val,p.size + q.size⟩⟩
instance : Pow Code ℕ := ⟨fun p i => ⟨p.val^i,p.size^i⟩⟩
def Rep (w : ℕ) (y : ℝ) (c : Code) (r : ℝ) : Prop :=
  ∃ p : Co, enc ↑w p = c.val ∧ mass p ≤ c.size ∧ ev y p = r
variable {w : ℕ} {y a b : ℝ} {u v : Code}
theorem repC (w : ℕ) (y : ℝ) (i : ℤ) : Rep w y (C i) i :=
  ⟨[i], by simp [enc,C], by simp [mass,C], by simp [ev]⟩
theorem repY (w : ℕ) (y : ℝ) : Rep w y (Y w) y :=
  ⟨[0,1], by simp [enc,Y], by simp [mass,Y], by simp [ev]⟩
theorem Rep.add (hu : Rep w y u a) (hv : Rep w y v b) : Rep w y (u+v) (a+b) := by
  obtain ⟨p,hp,mp,rfl⟩ := hu
  obtain ⟨q,hq,mq,rfl⟩ := hv
  exact ⟨Ladder.add p q, by rw [enc_add,hp,hq]; rfl, (mass_add p q).trans (Nat.add_le_add mp mq), ev_add y p q⟩
theorem Rep.mul (hu : Rep w y u a) (hv : Rep w y v b) : Rep w y (u*v) (a*b) := by
  obtain ⟨p,hp,mp,rfl⟩ := hu
  obtain ⟨q,hq,mq,rfl⟩ := hv
  exact ⟨Ladder.mul p q, by rw [enc_mul,hp,hq]; rfl, (mass_mul p q).trans (Nat.mul_le_mul mp mq), ev_mul y p q⟩
theorem Rep.sub (hu : Rep w y u a) (hv : Rep w y v b) : Rep w y (u-v) (a-b) := by
  have h := hu.add ((repC w y (-1)).mul hv)
  have e : u + C (-1)*v = u-v := by
    change Code.mk (u.val + (-1)*v.val) (u.size + (-1:ℤ).natAbs * v.size) = Code.mk (u.val-v.val) (u.size+v.size)
    simp [sub_eq_add_neg]
  rw [e] at h
  simpa [sub_eq_add_neg] using h
theorem Rep.pow (hu : Rep w y u a) (n : ℕ) : Rep w y (u^n) (a^n) := by
  induction n with
  | zero =>
    have e : u^(0:ℕ) = C 1 := by change Code.mk (u.val^0) (u.size^0) = C 1; simp [C]
    rw [e,pow_zero]; simpa using repC w y 1
  | succ n ih =>
    have e : u^(n+1) = (u^n)*u := by
      change Code.mk (u.val^(n+1)) (u.size^(n+1)) = Code.mk (u.val^n*u.val) (u.size^n*u.size)
      rw [pow_succ,pow_succ]
    rw [e,pow_succ]
    exact ih.mul hu

def pos (w n : ℕ) (u : Code) : Bool :=
  let v := u.val.toNat
  decide (u.size < half w) && decide (v % base w ≠ 0) &&
    decide (v < base w ^ n) && decide (v &&& mask w n = 0)

theorem Rep.positive (hu : Rep (base w) y u a) (hy : 0 ≤ y) {n : ℕ} (ht : pos w n u) : 0 < a := by
  obtain ⟨p,hp,mp,rfl⟩ := hu
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨sm, nz⟩, lt⟩, ht⟩ := ht
  have h : 0 ≤ u.val := by
    by_contra! hh
    exact nz (by rw [Int.toNat_of_nonpos hh.le, Nat.zero_mod])
  have e := hp.trans (Int.toNat_of_nonneg h).symm
  have ok := unpack (mp.trans_lt sm) _ _ e ht lt
  cases p with
  | nil => simp [enc] at hp; simp [← hp] at nz
  | cons c p =>
    rw [enc] at e
    simp only [nn,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hc : 0 < c := by
      have ct := ok.1
      by_contra! hh
      have hz : c = 0 := by omega
      rw [hz,zero_add] at e
      apply nz
      have t := congrArg (fun a : ℤ => a % ↑(base w)) e
      simp only [Int.mul_emod_right, ← Int.natCast_emod] at t
      omega
    have hp' : 0 ≤ ev y p := by
      rcases hy.eq_or_lt with rfl|hy
      · cases p with
        | nil => simp [ev]
        | cons d p =>
          have hh := ok.2
          simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
          simpa [ev] using hh.1
      · exact ev_nn hy ok.2
    rw [ev]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hc) (mul_nonneg hy hp')

def equal (w : ℕ) (u v : Code) : Bool :=
  decide ((u-v).size < half w) && decide ((u-v).val = 0)
/-- The identity checker may use any radix larger than every absolute
coefficient. An odd offset keeps nonzero high-degree terms visible in
the low bits of the integer during kernel reduction. -/
def oddBase (w : ℕ) := base w + 1000000007

theorem enc_zero {p : Co} (sm : mass p < half w) (h : enc (oddBase w) p = 0) (y : ℝ) :
    ev y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [mass] at sm
    rw [enc] at h
    have ht : enc (oddBase w) p = 0 := by
      by_contra hn
      have ha : a = -((oddBase w : ℤ) * enc (oddBase w) p) := eq_neg_of_add_eq_zero_left h
      have hm := congrArg Int.natAbs ha
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at hm
      have ge := Nat.le_mul_of_pos_right (oddBase w) (Int.natAbs_pos.mpr hn)
      have hb : half w ≤ oddBase w := by unfold oddBase; rw [base_twice]; omega
      omega
    have ha : a = 0 := by simpa [ht] using h
    rw [ev,ha,ih (by omega) ht]; simp
theorem Rep.eq (hu : Rep (oddBase w) y u a) (hv : Rep (oddBase w) y v b)
    (ht : equal w u v) : a=b := by
  obtain ⟨p,hp,mp,hf⟩ := hu.sub hv
  simp only [equal,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact sub_eq_zero.mp (hf.symm.trans (enc_zero (mp.trans_lt ht.1) (hp.trans ht.2) y))
end Five.Packed
