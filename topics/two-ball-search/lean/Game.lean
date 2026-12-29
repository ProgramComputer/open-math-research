import Raw

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {v b : ℝ} {t z : ℕ → ℝ} {d e : Draw 1}

def game (p : Play) (x : ℕ) (t z : ℕ → ℝ) (b : ℝ) (d e : Draw 1) (f : Play → ℝ) :=
  d.E fun r => spin e (adjust z b r) (fun q => f (inject p x t r q))

def expected (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (x : ℕ)
    (t z : ℕ → ℝ) (b : ℝ) (d e : Draw 1) (i j : ℕ) :=
  game p x t z b d e (fun y => cost (insert x s) c y i j)

theorem sum_game (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (x : ℕ)
    (t z : ℕ → ℝ) (b : ℝ) (d e : Draw 1) (f : ℕ → ℕ → ℝ) :
    game p x t z b d e (bill (insert x s) c f) =
    mass (insert x s) (fun i j => f i j * expected s c p x t z b d e i j) := by
  simp only [game,bill,expected,spin.mean,spin.scale,d.mean,d.scale]

theorem prod_game (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (x : ℕ)
    (t z : ℕ → ℝ) (b : ℝ) (d e : Draw 1) :
    mass (insert x s) (fun i j => w c i j * expected s c p x t z b d e i j) =
    J c (insert x s) := by
  rw [← sum_game]
  unfold game
  simp only [equalizer,spin.fixed,d.fixed]

theorem sym_game : expected s c p x t z b d e i j = expected s c p x t z b d e j i := by
  unfold expected
  congr 1
  exact funext fun _ => cost_swap ..

theorem play_game (hx : x ∉ s) (ha : 0 < c x) (h : Respects s l p)
    (f : ℕ → ℕ → ℝ) (v b : ℝ) (z : ℕ → ℝ) (d e : Draw 1) :
    ∃ P : Play, Respects (insert x s) (price x (c x) v l) P ∧
      bill (insert x s) c f P ≤ mass (insert x s)
        (fun i j => f i j * expected s c p x (lag x (c x) v l) z b d e i j) := by
  rw [← sum_game,game]
  let g := fun r q => bill (insert x s) c f (inject p x (lag x (c x) v l) r q)
  obtain ⟨r,hr,_,he⟩ := d.select (fun r => spin e (adjust z b r) (g r))
  obtain ⟨q,hq⟩ := spin.select e (adjust z b r) (g r)
  exact ⟨_,respects_insert hx ha h hr (q := q),hq.trans he⟩

theorem mean_old (hx : x ∉ s) (ha : 0 < c x) (h : Respects s l p)
    (ht : ∀ i ∈ insert x s, d.E (flag (lag x (c x) v l i)) = lag x (c x) v l i)
    (hi : i ∈ s) (hj : j ∈ s) :
    expected s c p x (lag x (c x) v l) z b d e i j + L l i j =
      cost s c p i j + L (price x (c x) v l) i j := by
  let y := lag x (c x) v l
  have hm : d.E (flag (max (y i) (y j))) = max (y i) (y j) := by
    rcases le_total (y i) (y j) with a|a
    · rw [max_eq_right a]
      exact ht _ (mem_insert_of_mem hj)
    rw [max_eq_left a]
    exact ht _ (mem_insert_of_mem hi)
  have tx : y x = 0 := by simp [y,lag]
  have f : expected s c p x y z b d e i j = d.E (fun r =>
      cost s c p i j + c x * (1 - flag (max (y i) (y j)) r)) := by
    refine d.congr fun r hr _ => ?_
    have hy : Follows s y p := follow_lag hx ha h
    simp only [inject_old hx hy hi hj tx hr,spin.fixed]
  rw [f,d.add,d.fixed,d.scale,d.sub,d.fixed,hm,
    update (i := i) (j := j) (x := x) (fun g => hx (g ▸ hi)) (fun g => hx (g ▸ hj)) ha]
  unfold y
  ring

theorem mean_new (hx : x ∉ s) (tx : t x = 0) (h : ∀ i ∈ insert x s, t i ≤ b)
    (he : ∀ i ∈ insert x s, e.E (flag (z i)) = z i)
    (hb : d.E (flag b) = b) (ht : ∀ i ∈ insert x s, d.E (flag (t i)) = t i)
    (hj : j ∈ insert x s) :
    expected s c p x t z b d e x j =
      c x + D c (insert x s)/2 + score s c t x j/2 +
        (1-b)/2 * bias (insert x s) c z j := by
  rw [← raw_average hb ht hj]
  exact d.congr fun _ hr _ => row_raw hx tx hr h he hj

end PairSearch
end
