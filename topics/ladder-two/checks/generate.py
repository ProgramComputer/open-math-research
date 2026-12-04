"""Regenerate four Lean modules. Run from the topic lean/ directory with python ../checks/generate.py."""
from setup import *
from itertools import combinations
from pathlib import Path
pairs=list(combinations(range(6),2))
I=range(15)
a=ext(2);r=a[0]//2
B=[r]
for v in a[1:]:B.append(B[-1]*r+v)
def shift(U):
 z=[P() for _ in I]
 for d,(i,j) in enumerate(pairs):
  if j<5:z[pairs.index((i+1,j+1))]+=U[d]
  else:
   for k,v in enumerate(c[::-1]):
    if k!=i+1:z[pairs.index(tuple(sorted((i+1,k))))]+=U[d]*v*(1 if k>i+1 else -1)
 return z
def sub(A,B,p):return [u-p*v for u,v in zip(A,B)]
H=[[P([1])]+[P() for _ in range(14)]]
for k in I:H.append(sub(shift(shift(H[-1])),H[min(k,1)],B[max(0,k-1)]))
assert H[-1]==[B[-1]]+[P()]*14
def li(v):return '['+','.join(str(i) for i in v)+']'
def vec(A):return '⟨'+',\n  '.join(li(v) for v in A)+'⟩'
def plus(L):return ' +\n    '.join(L)
def adds(L):
 if not L:return '[]'
 if len(L)==1:return L[0]
 return '(add '+L[0]+' '+adds(L[1:])+')'
def emit(s):print(s,file=out)
def start(n,imports):
 global out
 out=open(n+'.lean','w')
 for i in imports:emit('import '+i)
 emit('''open Polynomial
namespace Ladder
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
noncomputable section
''')
def end():
 emit('end\nend Ladder');out.close()
start('LadderShift',['LadderPoly'])
emit('structure Vec where')
for i in I:emit(f'  c{i} : Co')
emit('''def minor (f : ℕ → ℝ) (n i j : ℕ) := f (n+i+1)*f (n+j) - f (n+i)*f (n+j+1)
def act (v : Vec) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
    '''+plus([f'ev x v.c{k} * minor f n {i} {j}' for k,(i,j) in enumerate(pairs)]))
emit('def step (v : Vec) : Vec := ⟨')
ss=[[] for i in I]
for d,(i,j) in enumerate(pairs):
 if j<5:ss[pairs.index((i+1,j+1))].append(f'v.c{d}')
 else:
  for k,v in enumerate(c[::-1]):
   if k!=i+1:ss[pairs.index(tuple(sorted((i+1,k))))].append(f'(mul {li(v*(1 if k>i+1 else -1))} v.c{d})')
emit('  '+',\n  '.join(adds(u) for u in ss)+'⟩')
emit('''def Rec (x : ℝ) (f : ℕ → ℝ) : Prop := ∀ n : ℕ, f (n+6) =
  (1-2*x)*f (n+5) - 6*x*f (n+4) - x*(1-7*x-x^2)*f (n+3) +
  x^2*(1-x)*f (n+2) + x^3*(x+1)*f (n+1) - x^4*f n

theorem rec_eval {W : ℕ → ℝ[X]} (h : Rows W) (x : ℝ) :
    Rec x (fun n => (W n).eval (-x)) := by
  intro n
  dsimp only
  rw [h.recur]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat]
  ring

theorem act_step (v : Vec) {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (n : ℕ) :
    act v x f (n+1) = act (step v) x f n := by
  simp only [act, step, ev_add, ev_mul, minor, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  have h7 := h (n+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h7
  rw [h7, h n]
  simp only [ev, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring
''')
emit('''def sumV (v w : Vec) (p : Co) : Vec := ⟨'''+',\n  '.join(f'add v.c{i} (mul p w.c{i})' for i in I)+'⟩')
emit('''theorem act_sum (v w : Vec) (p : Co) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act (sumV v w p) x f n = act v x f n + ev x p * act w x f n := by
  simp only [act, sumV, ev_add, ev_mul]
  ring
''')
emit('def same (v w : Vec) : Bool :=\n  '+' &&\n  '.join(f'zeros (add v.c{i} (opp w.c{i}))' for i in I))
emit('''theorem act_same {v w : Vec} (h : same v w = true) (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v x f n = act w x f n := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨'''+('⟨'*13)+'h0, h1'+''.join('⟩, h'+str(i) for i in range(2,15))+'''⟩ := h
  simp only [act, '''+', '.join(f'checked h{i} x' for i in I)+']')
end()
start('LadderOrbit',['LadderShift'])
for i,V in enumerate(H):
 emit(f'def v{i} : Vec := '+vec(V))
 if i<15:emit(f'def b{i} : Co := '+li(B[i]))
for i in I:
 emit(f'''theorem mid{i} : same (step v{i}) {vec(shift(H[i]))} = true := by decide +kernel
theorem orbit{i} : same (step {vec(shift(H[i]))}) (sumV v{i+1} v{min(i,1)} b{max(0,i-1)}) = true := by decide +kernel
theorem shift{i} {{x : ℝ}} {{f : ℕ → ℝ}} (h : Rec x f) (n : ℕ) :
    act v{i} x f (n+2) = act v{i+1} x f n + ev x b{max(0,i-1)} * act v{min(i,1)} x f n := by
  rw [act_step v{i} h (n+1), act_same mid{i}, act_step _ h n, act_same orbit{i}, act_sum]
theorem pos{i} {{x : ℝ}} (hx : 0 < x) : 0 < ev x b{i} :=
  ev_pos hx (by decide +kernel) (by decide +kernel)
''')
end()
start('LadderFinite',['LadderPoly'])
emit('''def det (f : ℕ → ℝ) (n : ℕ) := (f (n+1))^2 - f n * f (n+2)
def radius : Co := [0,1,8,14,2]
def growth (f : ℕ → ℝ) (x : ℝ) (n : ℕ) := det f (n+2) - ev x radius * det f n
def F (W : ℕ → ℝ[X]) (x : ℝ) (n : ℕ) := (W n).eval (-x)
theorem positive_table {x : ℝ} {p : Co} {y : ℝ} (hx : 0 < x)
    (e : y = ev x p) (h : nn p = true) (g : nz p = true) : 0 < y :=
  e.symm ▸ ev_pos hx h g

theorem positive_cap {x : ℝ} {B : ℤ} {u v p : Co} {y : ℝ}
    (hx : 0 < x) (hb : x ≤ (B : ℝ)) (e : y = ev x p)
    (he : zeros (add p (opp (add u (mul [B,-1] v)))) = true)
    (hu : nn u = true) (gu : nz u = true) (hv : nn v = true) : 0 < y := by
  rw [e, checked he, ev_add, ev_mul]
  simpa [ev, sub_eq_add_neg] using bounded_pos hx hb hu gu hv

variable {W : ℕ → ℝ[X]}
''')
for i in range(41):emit(f'def row{i} : Co := {li(L[i])}')
for i in range(39):emit(f'def gap{i} : Co := {li(D[i])}')
for i in range(6):
 emit(f'''theorem row_eq{i} (h : Rows W) (x : ℝ) : F W x {i} = ev x row{i} := by
  simp [F, h.init{i}, ev, row{i}]
  <;> ring''')
for i in range(6,41):
 exp=adds([f'(mul {li(v)} row{i-j-1})' for j,v in enumerate(c)])
 emit(f'''theorem row_eq{i} (h : Rows W) (x : ℝ) : F W x {i} = ev x row{i} := by
  have e := checked (u := {exp}) (v := row{i}) (by decide +kernel) x
  rw [← e]
  simp only [ev_add, ev_mul, '''+', '.join(f'← row_eq{i-j-1} h x' for j in range(6))+f''']
  unfold F
  rw [show W {i} = _ from h.recur {i-6}]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat,
    ev, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring''')
def certify(f,eq,b):
 if min(f)>=0:return f'exact positive_table hx ({eq}) (by decide +kernel) (by decide +kernel)'
 v=-f.leading_coefficient()*x**(f.degree()-1);u=f-(b-x)*v
 assert min(u)>=0
 return f'''exact positive_cap (B := {b}) (u := {li(u)}) (v := {li(v)}) hx (by simpa using hb)
    ({eq}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'''
for i in range(39):
 b=2 if i==0 else 12 if i<=2 else 25 if i<=4 else 100
 emit(f'''theorem gap_eq{i} (h : Rows W) (x : ℝ) : det (F W x) {i} = ev x gap{i} := by
  have e := checked (u := add (mul row{i+1} row{i+1}) (opp (mul row{i} row{i+2}))) (v := gap{i})
    (by decide +kernel) x
  rw [← e, ev_add, ev_opp, ev_mul, ev_mul]
  change (F W x {i+1})^2 - F W x {i} * F W x {i+2} = _
  rw [row_eq{i+1} h, row_eq{i} h, row_eq{i+2} h]
  ring
theorem gap_pos{i} (h : Rows W) {{x : ℝ}} (hx : 0 < x) (hb : x ≤ {b}) : 0 < det (F W x) {i} := by
  {certify(D[i],f'gap_eq{i} h x',b)}''')
for i in range(7,37):
 if i>=7 and i<37:
  f=D[i+2]-r*D[i]
  emit(f'''def dif{i} : Co := {li(f)}
theorem growth_pos{i} (h : Rows W) {{x : ℝ}} (hx : 0 < x) (hb : x ≤ 100) :
    0 < growth (F W x) x {i} := by
  have e : growth (F W x) x {i} = ev x dif{i} := by
    rw [← checked (u := add gap{i+2} (opp (mul radius gap{i}))) (v := dif{i}) (by decide +kernel) x,
      ev_add, ev_opp, ev_mul]
    change det (F W x) {i+2} - ev x radius * det (F W x) {i} = _
    rw [gap_eq{i+2} h, gap_eq{i} h]
    ring
  {certify(f,'e',100)}''')
end()
start('LadderPositive',['LadderOrbit','LadderFinite','LadderBoundary','Mathlib.Tactic.IntervalCases'])
emit('''
theorem initial_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : act v0 x f n = det f n := by
  simp [act, v0, ev, minor, det]
  ring

theorem final_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v15 x f n = ev x b14 * det f n := by
  change act (⟨b14, [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩ : Vec) x f n = _
  simp only [act, ev, zero_mul, add_zero, minor, det, Nat.add_zero]
  ring

theorem growth_act {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (n : ℕ) :
    act v1 x f n = growth f x n := by
  have e := shift0 h n
  rw [initial_act, initial_act] at e
  exact (eq_sub_of_add_eq e.symm : act v1 x f n = det f (n+2) - ev x b0 * det f n)

theorem growth_step {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (hx : 0 < x) (n : ℕ)
    (hd : 0 < det f n) (he : ∀ i, i ≤ 27 → 0 < growth f x (n+i)) :
    0 < growth f x (n+28) := by
  have hp (i : ℕ) (hi : i ≤ 27) : 0 < act v1 x f (n+i) := by
    rw [growth_act h]
    exact he i hi
  rw [← growth_act h]
''')
for i in range(1,15):
 j=28-2*i
 emit(f'  rw [shift{i} h (n+{j})]\n  refine add_pos ?_ (mul_pos (pos{i-1} hx) (hp {j} (by decide)))')
emit('''  rw [final_act]
  exact mul_pos (pos14 hx) hd

theorem after_seven {W : ℕ → ℝ[X]} (h : Rows W) {x : ℝ} (hx : 0 < x) (hb : x ≤ 100)
    (n : ℕ) (hn : 7 ≤ n) : 0 < det (F W x) n ∧ 0 < growth (F W x) x n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 36
    · interval_cases n
''')
for n in range(7,37):emit(f'      · exact ⟨gap_pos{n} h hx hb, growth_pos{n} h hx hb⟩')
emit('''    have hrec : Rec x (F W x) := rec_eval h x
    have inc : 0 < growth (F W x) x n := by
      have eqn : n = n-28+28 := by omega
      rw [eqn]
      apply growth_step hrec hx (n-28) (ih (n-28) (by omega) (by omega)).1
      intro i hi
      exact (ih (n-28+i) (by omega) (by omega)).2
    refine ⟨?_, inc⟩
    have d := (ih (n-2) (by omega) (by omega)).1
    have p := mul_pos (pos0 hx) d
    unfold growth at inc
    change 0 < det (F W x) (n+2) - ev x b0 * det (F W x) n at inc
    have g := (ih (n-2) (by omega) (by omega)).2
    unfold growth at g
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at g
    exact lt_trans p (sub_pos.mp g)

theorem gap_positive {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) (x : ℝ)
    (hx : 0 < x) (hb : x ≤ bound (n+1)) :
    0 < ((W (n+1)).eval (-x))^2 - (W n).eval (-x)*(W (n+2)).eval (-x) := by
  change 0 < det (F W x) n
  by_cases hs : n ≤ 6
  · interval_cases n''')
for n in range(7):emit(f'    · exact gap_pos{n} h hx (by simpa [bound] using hb)')
emit('''  have h100 : x ≤ 100 := hb.trans (by unfold bound; split_ifs <;> norm_num)
  exact (after_seven h hx h100 n (by omega)).1

#print axioms gap_positive''')
end()
