module
public import TriAPX.Elbow

/-! The two cyclic orders of sockets require only five short routes. -/
@[expose] public section
namespace TriAPX.Exit
open Strip

inductive Corner
  | bl | br | tl | tr
  deriving DecidableEq, Repr

open Corner
variable {m : ℤ}

def base (m : ℤ) : Corner → Site
  | bl => (-1,0)
  | br => (m+1,0)
  | tl => (-1,1)
  | tr => (m+1,1)

def direct : Route where
  len := 3
  atTime i := if i = 0 then (-1,0) else (-2,1-i)
  nonneg := by decide
  step i a b := by split_ifs <;> simp [Adj,dirs] <;> omega
  simple i a b j c d e := by split_ifs at e <;> simp at e <;> omega

def escape (m : ℤ) (a : 0 ≤ m) (small : Bool) : Corner → Route
  | bl => if small then over 0 2 4 (m+5) (by omega) (by omega) (by omega) (by omega) else direct
  | br => elbow (m+1) 0 (m+2) (by omega) (by omega)
  | tl => over 1 1 3 (m+4) (by omega) (by omega) (by omega) (by omega)
  | tr => elbow (m+1) 1 (m+3) (by omega) (by omega)

def exitX (m : ℤ) (small : Bool) : Corner → ℤ
  | bl => if small then m+5 else -2
  | br => m+2
  | tl => m+4
  | tr => m+3

theorem starts (a : 0 ≤ m) (small : Bool) (c : Corner) : (escape m a small c).start = base m c := by
  cases c <;> simp only [escape,base]
  · split
    · exact (over_ends ..).1
    rfl
  · exact (elbow_ends ..).1
  · exact (over_ends ..).1
  exact (elbow_ends ..).1

theorem ends (a : 0 ≤ m) (small : Bool) (c : Corner) :
    (escape m a small c).finish = (exitX m small c,-2) := by
  cases c <;> simp only [escape,exitX]
  · split
    · exact (over_ends ..).2
    rfl
  · exact (elbow_ends ..).2
  · exact (over_ends ..).2
  exact (elbow_ends ..).2

end TriAPX.Exit
