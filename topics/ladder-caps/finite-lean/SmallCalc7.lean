import SevenEightJet

namespace Six.CapsSevenEight.Cap7

abbrev Table := List Jet

def valid (u : State) : Prop :=
  match u with
  | .split a b => a < 8 ∧ b < 8
  | .joint k => k < 8

def index : State → ℕ
  | .split a b => 8*a+b
  | .joint k => 64+k

def state (i : ℕ) : State :=
  if i < 64 then .split (i / 8) (i % 8) else .joint (i-64)

theorem index_lt {u : State} (h : valid u) : index u < 72 := by
  cases u <;> simp [valid,index] at * <;> omega

theorem state_index {u : State} (h : valid u) : state (index u) = u := by
  cases u with
  | split a b =>
    simp [valid] at h
    have h₁ : 8*a+b < 64 := by omega
    have h₂ : (8*a+b)/8 = a := by omega
    have h₃ : (8*a+b)%8 = b := by omega
    simp [state,index,h₁,h₂,h₃]
  | joint k => simp [state,index]

theorem cap_valid (u : State) : u.cap 7 = true ↔ valid u := by
  cases u <;> simp [valid, State.cap] <;> omega

theorem flip_valid {u : State} (h : valid u) : valid u.flip := by
  cases u <;> simp [valid,State.flip] at * <;> tauto

theorem slide_false_valid {u : State} (h : valid u) : valid (u.slide false).1 := by
  cases u <;> simp [valid,State.slide] at * <;> omega

def fetch (t : Table) (u : State) : Jet := t[index u]?.getD (0,0,0)
def tabulate (f : State → Jet) : Table := (List.range 72).map (fun i => f (state i))

theorem fetch_tabulate (f : State → Jet) {u : State} (h : valid u) :
    fetch (tabulate f) u = f u := by
  simp [fetch, tabulate, List.getElem?_range (index_lt h), state_index h]

theorem accept_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) (u : State) :
    jaccept 7 f u = jaccept 7 g u := by
  simp only [jaccept]
  split
  · exact h u ((cap_valid u).mp (by assumption))
  · rfl

theorem bridge_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jbridge 7 f u = jbridge 7 g u := by
  simp [jbridge, h u hu, accept_agrees h]

theorem move_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jmove 7 f u = jmove 7 g u := by
  simp [jmove, h _ (slide_false_valid hu), accept_agrees h]

theorem transfer_agrees {f g : State → Jet}
    (h : ∀ u, valid u → f u = g u) {u : State} (hu : valid u) :
    jtransfer 7 f u = jtransfer 7 g u := by
  exact move_agrees (fun _ hv => move_agrees
    (fun _ hw => bridge_agrees h (flip_valid hw)) (flip_valid hv)) hu

def initial : Table := tabulate jfinish

def advance (t : Table) : Table := tabulate (jtransfer 7 (fetch t))

def table : ℕ → Table
  | 0 => initial
  | n+1 => advance (table n)

theorem fetch_table (n : ℕ) (u : State) (h : valid u) :
    fetch (table n) u = jfuture 7 n u := by
  induction n generalizing u with
  | zero => exact fetch_tabulate _ h
  | succ n ih =>
    rw [table, advance, fetch_tabulate _ h]
    exact transfer_agrees ih h

theorem lag_of_table (t : Table) (h : t = table 7)
    (hz : lag (jbridge 7 (fetch t) (.split 0 0)) < 0) :
    lag (jbridge 7 (jfuture 7 7) (.split 0 0)) < 0 := by
  rw [h, bridge_agrees (fetch_table 7) (by simp [valid] : valid (.split 0 0))] at hz
  exact hz

end Six.CapsSevenEight.Cap7
