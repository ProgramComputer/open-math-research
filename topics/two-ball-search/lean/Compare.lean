import Game

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {k v b : ℝ} {z : ℕ → ℝ} {d e : Draw 1}

def val (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (l : ℕ → ℝ) :=
  mass s (fun i j => f i j * L l i j)

theorem compare_total (hx : x ∉ s) (ha : 0 < c x) (h : Respects s l p)
    (ht : ∀ i ∈ insert x s, d.E (flag (lag x (c x) v l i)) = lag x (c x) v l i)
    (hk : ∀ j ∈ insert x s, expected s c p x (lag x (c x) v l) z b d e x j = k)
    (f : ℕ → ℕ → ℝ) (hs : ∀ i ∈ s, f i x = f x i) :
    mass (insert x s) (fun i j => f i j * expected s c p x (lag x (c x) v l) z b d e i j)
      - val (insert x s) f (price x (c x) v l) =
    bill s c f p - val s f l + (∑ j ∈ insert x s, f x j) * (k-v) := by
  let A := expected s c p x (lag x (c x) v l) z b d e
  let B := price x (c x) v l
  have eq : mass s (fun i j => f i j * A i j) + val s f l =
      bill s c f p + val s f B := by
    unfold bill val
    rw [← mass_add,← mass_add]
    apply mass_eq
    intro i hi j hj
    rw [← mul_add,← mul_add,show A i j + L l i j = _ from
      mean_old (z := z) (b := b) (e := e) hx ha h ht hi hj]
  have h₁ : ∀ i ∈ s, f i x * A i x = f x i * A x i := by
    intro i hi
    rw [hs i hi]
    exact congrArg (_ * ·) sym_game
  have h₂ : ∀ i ∈ s, f i x * L B i x = f x i * L B x i := by
    intro i hi
    rw [hs i hi,L,L,max_comm]
  have h₃ : (∑ i ∈ insert x s, f x i * A x i) = (∑ i ∈ insert x s, f x i) * k := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [show A x i = k from hk _ hi]
  have h₄ : (∑ i ∈ insert x s, f x i * L B x i) = (∑ i ∈ insert x s, f x i) * v := by
    simp only [B,row_price,sum_mul]
  change mass (insert x s) (fun i j => f i j * A i j) - val (insert x s) f B = _
  rw [val,mass_insert hx h₁,mass_insert hx h₂,h₃,h₄]
  unfold val at *
  linarith only [eq]

theorem common_price (hx : x ∉ s) (ha : 0 < c x) (hp : Pos s c)
    (g : Good s c l) (hf : Fills s c l x v)
    (h : Respects s l p)
    (ht : ∀ i ∈ insert x s, d.E (flag (lag x (c x) v l i)) = lag x (c x) v l i)
    (hk : ∀ j ∈ insert x s, expected s c p x (lag x (c x) v l) z b d e x j = k) :
    k = v := by
  have q := compare_total hx ha h ht hk (w c) (fun i _ => mul_comm _ _)
  rw [prod_game,equalizer] at q
  change J c (insert x s) - charge (insert x s) c (price x (c x) v l) =
    J c s - charge s c l + (∑ j ∈ insert x s, w c x j) * (k-v) at q
  rw [price_total hx g hf,g.balance,sub_self,sub_self,zero_add] at q
  have pos : 0 < ∑ j ∈ insert x s, w c x j := by
    apply sum_pos _ (insert_nonempty x s)
    intro i hi
    refine mul_pos ha ?_
    rcases mem_insert.mp hi with rfl|a
    · exact ha
    exact hp _ a
  exact sub_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_left pos.ne')

end PairSearch
end
