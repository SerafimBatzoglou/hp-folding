module

public import SquareFold.FiniteIndex

/-! Exact boundary of the two numerical inequalities, dropping the
specific geometry but retaining integrality and population bounds.
A feasible tuple does not assert that a word or drawing realizes it. -/
@[expose] public section
namespace SquareFold.Middle

def feasible (m N L T : ℤ) :=
  ∃ b a u : ℤ, L ≤ 2*b ∧ b ≤ L ∧ N ≤ 2*a ∧ a ≤ N ∧ b ≤ a ∧
    u ≤ 2*m ∧ v L T b a ≤ 4*L ∧ Possible m N L T b a u

def guess (m N L T b : ℤ) : Bool :=
  let a := max (max ((N+1)/2) b) (least m N L T b)
  let u := max 32 ((v L T b a+3)/4)
  decide (L ≤ 2*b ∧ b ≤ L ∧ N ≤ 2*a ∧ a ≤ N ∧ b ≤ a ∧
    u ≤ 2*m ∧ v L T b a ≤ 4*L ∧ 96*j m N L T b a ≤ 448*u-7*u^2 ∧
    v L T b a ≤ 4*u ∧ 0 ≤ u)

def probe (m N L T : ℤ) := guess m N L T ((L+1)/2) || guess m N L T ((L+1)/2+1)

def witness (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  probe m m r T || probe m r m T

def openSystem (i : Fin 292) : Prop :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  feasible m m r T ∨ feasible m r m T

theorem resolved : (List.finRange 292).all (fun i => easy i || witness i) = true := by
  decide +kernel

variable {m N L T b : ℤ}

theorem guess_sound (h : guess m N L T b = true) : feasible m N L T := by
  simp only [guess,decide_eq_true_eq] at h
  obtain ⟨l,x,y,z,o,c,d,e,f,g⟩ := h
  exact ⟨_,_,_,l,x,y,z,o,c,d,e,f,g⟩

theorem probe_sound (h : probe m N L T = true) : feasible m N L T := by
  rcases Bool.or_eq_true_iff.mp h with l|r
  · exact guess_sound l
  exact guess_sound r

theorem ruled_out (ok : test m N L T = true) (p : feasible m N L T) : False := by
  obtain ⟨b,a,u,lo,_,_,_,o,_,_,h⟩ := p
  exact not_possible ok lo o h

theorem exact_split (i : Fin 292) : easy i = false ↔ openSystem i := by
  constructor
  · intro e
    have a := List.all_eq_true.mp resolved i (by simp)
    simp only [e,Bool.false_or,witness,Bool.or_eq_true] at a
    exact a.imp probe_sound probe_sound
  intro op
  cases e : easy i with
  | false => rfl
  | true =>
    simp only [easy,Bool.and_eq_true] at e
    exact False.elim (op.elim (ruled_out e.1) (ruled_out e.2))

end SquareFold.Middle
