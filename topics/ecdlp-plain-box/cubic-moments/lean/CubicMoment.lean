import CubeExist
import CubeUnique
import CollisionCard
import VerticalMoment
import PrimeCorrelation
import TwistTail

open scoped BigOperators

namespace CubicMoment

variable {p : ℕ} [Fact p.Prime]

def normPair (p X u v : ℕ) : Prop :=
  1 ≤ u ∧ u < v ∧ v ≤ X ∧ u^2 + u*v + v^2 = p

noncomputable def correction (p X : ℕ) : ℕ := by
  classical
  exact if ∃ u v, normPair p X u v then 2 else 0

def points (p X : ℕ) [Fact p.Prime] (b : ZMod p) : ℕ :=
  VerticalMoment.pointCount (Finset.Icc 1 X) (fun n : ℕ => (n : ZMod p)^3) b

noncomputable def charSum (p X : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.Icc 1 X, quadraticChar (ZMod p) (x : ZMod p)

noncomputable def energy (p X : ℕ) [Fact p.Prime] : ℤ :=
  ∑ b ∈ (Finset.univ.erase 0 : Finset (ZMod p)), ((points p X b : ℤ) - X)^2

theorem cube_of_norm {u v : ℕ} (h : u^2+u*v+v^2=p) :
    (u:ZMod p)^3=(v:ZMod p)^3 := by
  have hz := congrArg (fun n : ℕ => (n : ZMod p)) h
  push_cast at hz
  rw [ZMod.natCast_self] at hz
  linear_combination ((u:ZMod p)-(v:ZMod p))*hz

theorem residue_cases (hp : 3<p) : p%3=1 ∨ p%3=2 := by
  have hn : ¬ 3 ∣ p := by
    intro hd
    have he := (Nat.dvd_prime (Fact.out : p.Prime)).mp hd
    omega
  omega

theorem geometry (hp : 3<p) (hm : p%3=1) :
    ∃ u v, normPair p p.sqrt u v ∧
      ∀ a b, normPair p p.sqrt a b → a=u ∧ b=v := by
  obtain ⟨u,v,hu,huv,hv,hc⟩ := CubeExist.exists_ordered hp hm
  refine ⟨u,v,⟨hu,huv,hv,CubeUnique.quadratic_eq_prime hm hu huv hv hc⟩,?_⟩
  intro a b h
  exact CubeUnique.ordered_collision_unique hp hm h.1 h.2.1 h.2.2.1 hu huv hv
    (cube_of_norm h.2.2.2) hc

theorem no_norm (hm : p%3=2) : ¬ ∃ a b, normPair p p.sqrt a b := by
  rintro ⟨a,b,h⟩
  exact CubeUnique.no_ordered_collision_of_mod_three hm h.1 h.2.1 h.2.2.1 (cube_of_norm h.2.2.2)

theorem collisions (hp : 3<p) {X : ℕ} (hX : X≤p.sqrt) :
    VerticalMoment.collisionCount (Finset.Icc 1 X) (fun n : ℕ => (n:ZMod p)^3) =
      X + correction p X := by
  classical
  unfold VerticalMoment.collisionCount correction
  have hcard : (Finset.Icc 1 X).card = X := by simp [Nat.card_Icc]
  split_ifs with h
  · obtain ⟨u,v,hu,huv,hv,hn⟩ := h
    have hc := cube_of_norm hn
    obtain hm | hm := residue_cases hp
    · conv_rhs => rw [← hcard]
      apply CollisionCard.card_of_unique_pair (Finset.Icc 1 X) (fun n : ℕ => (n:ZMod p)^3) (u:=u) (v:=v) (Finset.mem_Icc.mpr ⟨hu,by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega,hv⟩) huv hc
      intro a b ha hb hab hval
      exact CubeUnique.ordered_collision_unique hp hm (Finset.mem_Icc.mp ha).1 hab
        ((Finset.mem_Icc.mp hb).2.trans hX) hu huv (hv.trans hX) hval hc
    · exact False.elim (CubeUnique.no_ordered_collision_of_mod_three hm hu huv (hv.trans hX) hc)
  · rw [Nat.add_zero]
    conv_rhs => rw [← hcard]
    apply CollisionCard.card_of_no_pair (Finset.Icc 1 X) (fun n : ℕ => (n:ZMod p)^3)
    intro a b ha hb hab hc
    have ha' := (Finset.mem_Icc.mp ha).1
    have hb' := (Finset.mem_Icc.mp hb).2
    obtain hm | hm := residue_cases hp
    · exact h ⟨a,b,ha',hab,hb',CubeUnique.quadratic_eq_prime hm ha' hab (hb'.trans hX) hc⟩
    · exact CubeUnique.no_ordered_collision_of_mod_three hm ha' hab (hb'.trans hX) hc

private theorem char_cube (x : ZMod p) :
    quadraticChar (ZMod p) (x^3) = quadraticChar (ZMod p) x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [map_pow, pow_succ, quadraticChar_sq_one hx, one_mul]

theorem prefix_moment (hp : 3<p) {X : ℕ} (hX : X ≤ p.sqrt) :
    energy p X + (charSum p X)^2 =
      (p:ℤ) * (X + (correction p X : ℤ)) - (X:ℤ)^2 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hc : (Finset.Icc 1 X).card = X := by simp [Nat.card_Icc]
  have hzero : (points p X 0 : ℤ) - X = charSum p X := by
    unfold points charSum
    have hz := VerticalMoment.pointCount_centered hchar (Finset.Icc 1 X) (fun n : ℕ => (n:ZMod p)^3) (0:ZMod p)
    rw [hc] at hz
    simpa only [add_zero, char_cube] using hz
  have h := VerticalMoment.second_moment_nonzero hchar (PrimeCorrelation.zmod_autocorrelation (by omega : 2<p))
    (Finset.Icc 1 X) (fun n : ℕ => (n:ZMod p)^3)
  rw [collisions hp hX, hc] at h
  change energy p X = _ - _ - ((points p X 0 : ℤ) - X)^2 at h
  rw [hzero] at h
  push_cast at h
  linarith

theorem critical_moment (hp : 3<p) :
    energy p p.sqrt + (charSum p p.sqrt)^2 =
      (p:ℤ) * ((p.sqrt:ℤ) + (if p%3=1 then 2 else 0)) - (p.sqrt:ℤ)^2 := by
  rw [prefix_moment hp le_rfl]
  unfold correction
  obtain hm|hm := residue_cases hp
  · obtain ⟨u,v,h,_⟩ := geometry hp hm
    simp [hm, show ∃ u v, normPair p p.sqrt u v from ⟨u,v,h⟩]
  · simp [hm, no_norm hm]

theorem orbit_tail (hp : 3<p) {X : ℕ} (hX : X ≤ p.sqrt) (D : ℕ)
    {b₀ : ZMod p} (hb₀ : b₀ ≠ 0) :
    (D:ℤ)^2 * ↑(((Finset.univ.erase 0 : Finset (ZMod p)).filter
      (fun u => (D:ℤ)^2 ≤ ((points p X (b₀*u^6):ℤ)-X)^2)).card) ≤
      6 * ((p:ℤ) * (X + (correction p X : ℤ)) - (X:ℤ)^2 - (charSum p X)^2) := by
  have he := prefix_moment hp hX
  have ht := TwistTail.sextic_tail (fun b => (points p X b:ℤ)) X D hb₀
  change _ ≤ 6 * energy p X at ht
  linarith

end CubicMoment
