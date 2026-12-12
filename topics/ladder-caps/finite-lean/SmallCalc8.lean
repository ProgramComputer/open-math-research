import SevenEightJet

namespace Six.CapsSevenEight.Cap8

abbrev Table := List Jet

def valid (u : State) : Prop :=
  match u with
  | .split a b => a < 9 ∧ b < 9
  | .joint k => k < 9

def index : State → ℕ
  | .split a b => 9*a+b
  | .joint k => 81+k

def state (i : ℕ) : State :=
  if i < 81 then .split (i / 9) (i % 9) else .joint (i-81)

theorem index_lt {u : State} (h : valid u) : index u < 90 := by
  cases u <;> simp [valid,index] at * <;> omega

theorem state_index {u : State} (h : valid u) : state (index u) = u := by
  cases u with
  | split a b =>
    simp [valid] at h
    have h₁ : 9*a+b < 81 := by omega
    have h₂ : (9*a+b)/9 = a := by omega
    have h₃ : (9*a+b)%9 = b := by omega
    simp [state,index,h₁,h₂,h₃]
  | joint k => simp [state,index]

theorem cap_valid (u : State) : u.cap 8 = true ↔ valid u := by
  cases u <;> simp [valid, State.cap] <;> omega

theorem flip_valid {u : State} (h : valid u) : valid u.flip := by
  cases u <;> simp [valid,State.flip] at * <;> tauto

theorem slide_false_valid {u : State} (h : valid u) : valid (u.slide false).1 := by
  cases u <;> simp [valid,State.slide] at * <;> omega

def fetch (t : Table) (u : State) : Jet := t[index u]?.getD (0,0,0)
def tabulate (f : State → Jet) : Table := (List.range 90).map (fun i => f (state i))

theorem fetch_tabulate (f : State → Jet) {u : State} (h : valid u) :
    fetch (tabulate f) u = f u := by
  simp [fetch, tabulate, List.getElem?_range (index_lt h), state_index h]

theorem accept_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) (u : State) :
    jaccept 8 f u = jaccept 8 g u := by
  simp only [jaccept]
  split
  · exact h u ((cap_valid u).mp (by assumption))
  · rfl

theorem bridge_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jbridge 8 f u = jbridge 8 g u := by
  simp [jbridge, h u hu, accept_agrees h]

theorem move_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jmove 8 f u = jmove 8 g u := by
  simp [jmove, h _ (slide_false_valid hu), accept_agrees h]

theorem transfer_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jtransfer 8 f u = jtransfer 8 g u := by
  exact move_agrees (fun _ hv => move_agrees
    (fun _ hw => bridge_agrees h (flip_valid hw)) (flip_valid hv)) hu

def initial : Table := tabulate jfinish

def advance (t : Table) : Table := tabulate (jtransfer 8 (fetch t))

def table : ℕ → Table
  | 0 => initial
  | n+1 => advance (table n)

theorem fetch_table (n : ℕ) (u : State) (h : valid u) :
    fetch (table n) u = jfuture 8 n u := by
  induction n generalizing u with
  | zero => exact fetch_tabulate _ h
  | succ n ih =>
    rw [table, advance, fetch_tabulate _ h]
    exact transfer_agrees ih h

theorem lag_of_table (t : Table) (h : t = table 6)
    (hz : lag (jbridge 8 (fetch t) (.split 0 0)) < 0) :
    lag (jbridge 8 (jfuture 8 6) (.split 0 0)) < 0 := by
  rw [h, bridge_agrees (fetch_table 6) (by simp [valid] : valid (.split 0 0))] at hz
  exact hz

end Six.CapsSevenEight.Cap8
