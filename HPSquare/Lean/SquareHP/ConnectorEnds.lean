module

public import SquareHP.Connector

/-! Orient the endpoints in tape order. Index 21 is the free
    end of the last polar tail. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) {t : ℕ} {p : Site}

def armIn (t : ℕ) : Site := (if t < 11 then s.westX else B.eastX,↑(row t))
def armOut (t : ℕ) : Site := (if t < 11 then B.eastX else s.westX,↑(row t))
def nextEnd (t : ℕ) : Site := if t = 21 then (s.westX-B.tail,1) else B.armIn t
def firstEnd : Site := (s.westX-B.tail,0)

theorem regular_ends (ht : t < 20) (ne : t ≠ 10) :
    (B.armOut t = (B.eastX,↑(lowerRow t)) ∧
      B.armIn (t+1) = (s.westX,(lowerRow t:ℤ)+2)) ∨
    (B.armOut t = (s.westX,(lowerRow t:ℤ)+2) ∧
      B.armIn (t+1) = (B.eastX,↑(lowerRow t))) := by
  dsimp only [armIn,armOut,row,lowerRow,Prod.mk.injEq]
  split_ifs <;> simp [Prod.mk.injEq] <;> omega

theorem regular_path (ht : t < 20) (ne : t ≠ 10) :
    B.connector (t+1) = arch s.westX B.eastX B.R (lowerRow t) := by
  rw [connector,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel]

theorem port_meets (ht : t ≤ 21) (w : B.connector t p)
    (x : s.westX ≤ p.1) (y : p.1 ≤ B.eastX) (z : p.2 < B.R) :
    (t < 21 ∧ p = B.armIn t) ∨ (∃ j, t = j+1 ∧ p = B.armOut j) := by
  cases t with
  | zero =>
    change trail s.westX B.tail 0 p at w
    exact .inl ⟨by decide,Prod.ext (le_antisymm w.2.2 x) w.1⟩
  | succ j =>
    by_cases last : j = 20
    · subst j
      change trail s.westX B.tail 1 p at w
      exact .inr ⟨20,rfl,Prod.ext (le_antisymm w.2.2 x) w.1⟩
    by_cases turn : j = 10
    · subst j
      change turnBack B.eastX B.R p at w
      rcases turn_meets B.outer_large w y with e|e
      · exact .inr ⟨10,rfl,e⟩
      exact .inl ⟨by decide,e⟩
    have h : j < 20 := by omega
    rw [B.regular_path h turn] at w
    have m := (pair h turn).1
    have d := arch_meets (by omega : (lowerRow j:ℤ) ≤ 18) w x y z
    rcases B.regular_ends h turn with ⟨a,b⟩|⟨a,b⟩
    · exact d.elim (fun e => .inr ⟨j,rfl,e.trans a.symm⟩)
        (fun e => .inl ⟨by omega,e.trans b.symm⟩)
    exact d.elim (fun e => .inl ⟨by omega,e.trans b.symm⟩)
      (fun e => .inr ⟨j,rfl,e.trans a.symm⟩)

end SquareHP.Rails.Size.Program
