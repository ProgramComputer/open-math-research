import Compare
import Delay

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {v : ℝ}

theorem calibrated (s : Finset ℕ) (t : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ b) :
    ∃ d : Draw 1, d.E (flag b) = b ∧ ∀ i ∈ s, d.E (flag (t i)) = t i := by
  have r : ∀ y ∈ insert b (s.image t), 0 ≤ y ∧ y ≤ 1 := by
    intro y hy
    rcases mem_insert.mp hy with rfl|e
    · exact hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    exact ⟨(ht _ hi).1,(ht _ hi).2.trans hb.2⟩
  obtain ⟨d,q⟩ := cuts _ 1 zero_le_one r
  exact ⟨d,q _ (mem_insert_self ..),fun i hi => q _ (mem_insert_of_mem (mem_image_of_mem t hi))⟩

theorem expenses (hx : x ∉ s) (hp : Pos s c) (ha : 0 < c x)
    (hc : ∀ i ∈ s, c i ≤ c x) (hd : Desc s c) (g : Good s c l) (hf : Fills s c l x v) :
    ∃ b : ℝ, (0 ≤ b ∧ b ≤ 1) ∧
      (∀ i ∈ insert x s, 0 ≤ lag x (c x) v l i ∧ lag x (c x) v l i ≤ b) ∧
      (D c (insert x s) + max (c x) (D c s)) * b ≤ D c s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp [lag,D]⟩
  obtain ⟨u,m,t⟩ := top_exists hs l
  have ord : ∀ i ∈ s \ u, ∀ j ∈ u, c j ≤ c i :=
    fun i hi j hj => hd i (mem_sdiff.mp hi).1 j (t.sub hj) (t.past g.sorted i hi j hj).le
  let b := max 0 ((c x + m - v) / c x)
  have bound : (D c (insert x s) + max (c x) (D c s)) * b ≤ D c s :=
    delay_bound hx hp ha hc t.sub t.ne ord (t.identity hp g) (top_paid hp t hf)
  have hb : b ≤ 1 := by
    have q := pos_sum hp hs
    have w : D c s < D c (insert x s) + max (c x) (D c s) := by
      rw [D_insert hx]
      linarith only [ha,le_max_left (c x) (D c s)]
    exact le_of_not_gt fun f => by
      have e := mul_lt_mul_of_pos_left f (q.trans w)
      linarith only [bound,e,w]
  refine ⟨b,⟨le_max_left ..,hb⟩,?_,bound⟩
  intro i hi
  rcases mem_insert.mp hi with g|e
  · subst i
    simp only [lag,↓reduceIte]
    exact ⟨le_rfl,le_max_left ..⟩
  have a : i ≠ x := fun f => hx (f ▸ e)
  simp only [lag,a,↓reduceIte]
  exact ⟨le_max_left ..,max_le_max le_rfl
    (div_le_div_of_nonneg_right (by linarith only [t.le i e]) ha.le)⟩

theorem extend (hx : x ∉ s) (hp : Pos s c) (ha : 0 < c x)
    (hc : ∀ i ∈ s, c i ≤ c x) (hd : Desc s c) (g : Good s c l)
    (he : ∀ i ∈ s, x < i) (hf : Fills s c l x v) :
    Good (insert x s) c (price x (c x) v l) := by
  refine ⟨price_desc g.sorted he,price_total hx g hf,?_⟩
  intro f hw
  have hi : Pos (insert x s) c := by
    intro i h
    rcases mem_insert.mp h with rfl|a
    · exact ha
    exact hp i a
  obtain ⟨b,hb,ht,bd⟩ := expenses hx hp ha hc hd g hf
  obtain ⟨z,k,hz,hk⟩ := scores hx hi hc ht bd
  obtain ⟨d,hdb,hdt⟩ := calibrated _ _ _ hb ht
  obtain ⟨e,_,hez⟩ := calibrated _ _ 1 ⟨zero_le_one,le_rfl⟩ hz
  obtain ⟨p,h,u⟩ := g.upper f (fun i a j r => hw i (mem_insert_of_mem a) j (mem_insert_of_mem r))
  have m : ∀ j ∈ insert x s, expected s c p x (lag x (c x) v l) z b d e x j = k := by
    intro j hj
    rw [mean_new hx (by simp [lag]) (fun i y => (ht i y).2) hez hdb hdt hj]
    exact hk _ hj
  have kv := common_price hx ha hp g hf h hdt m
  obtain ⟨P,Y,Z⟩ := play_game hx ha h f v b z d e
  refine ⟨P,Y,Z.trans ?_⟩
  have eq := compare_total hx ha h hdt m f (fun i a =>
    (hw i (mem_insert_of_mem a) x (mem_insert_self ..)).2)
  rw [kv,sub_self,mul_zero,add_zero] at eq
  exact sub_nonpos.mp (eq.le.trans (sub_nonpos.mpr u))

theorem optimal_levels (s : Finset ℕ) (c : ℕ → ℝ) (hp : Pos s c) (hd : Desc s c) :
    ∃ l : ℕ → ℝ, Good s c l := by
  revert hp hd
  refine Finset.strongInductionOn s ?_
  intro s ih hp hd
  rcases s.eq_empty_or_nonempty with rfl|hs
  · refine ⟨c,by simp [Desc],by simp [charge,J,D,Q,R,mass],?_⟩
    intro f _
    exact ⟨⟨standard,fun _ => standard⟩,by simp [Respects],by simp [bill,mass]⟩
  let x := s.min' hs
  have hx : x ∈ s := min'_mem _ _
  have h := hp x hx
  have g : Pos (s.erase x) c := fun i hi => hp i (mem_of_mem_erase hi)
  have d : Desc (s.erase x) c := fun i hi j hj =>
    hd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
  have he : ∀ i ∈ s.erase x, x < i := fun i hi =>
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm
  obtain ⟨l,hl⟩ := ih _ (erase_ssubset hx) g d
  obtain ⟨v,hv⟩ := filling g h l
  have y := extend (notMem_erase x s) g h (fun i a => hd x hx i (mem_of_mem_erase a)
    (he _ a).le) d hl he hv
  rw [insert_erase hx] at y
  exact ⟨_,y⟩

end PairSearch
end
