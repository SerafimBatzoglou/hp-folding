module

public import SquareHP.ActivationRoof

/-! Assemble a pair of disjoint lanes, its reflection and the central
    straight lane at the actual row offsets 0,1,2,3,4. -/
@[expose] public section
namespace SquareHP.Draw

def down (p : Site) : Site := (p.1,-p.2)
def up (p : Site) : Site := (p.1,p.2+4)
def lower (S : Site → Prop) (p : Site) := S (down p)
def upper (S : Site → Prop) (p : Site) := S (p.1,p.2-4)

namespace Run
variable {a b : Site} {n : ℕ} {S : Site → Prop}

theorem below (r : Run a b n S) : Run (down a) (down b) n (lower S) := by
  apply r.transform
  · intro x y e
    simpa [down] using congrArg down e
  · intro x y h
    have := unit_cases h
    apply neighbor
    simp only [down]
    omega
  intro x h
  simpa [lower,down]

theorem above (r : Run a b n S) : Run (up a) (up b) n (upper S) := by
  apply r.transform
  · intro x y e
    simp only [up,Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)
  · intro x y h
    have := unit_cases h
    apply neighbor
    simp only [up]
    omega
  intro x h
  simpa [upper,up]

end Run

def bank (O I : Site → Prop) (d r : ℕ) : Site → Prop :=
  if r = 0 then lower O else if r = 1 then lower I else if r = 2 then rect 0 2 (d+1) 1
  else if r = 3 then upper I else upper O

structure Pair (O I : Site → Prop) (d m n : ℕ) : Prop where
  outside : Run (0,0) (d,0) (m+1) O
  inside : Run (0,-1) (d,-1) (n+1) I
  sep : ∀ p, O p → I p → False
  olimit : ∀ p, O p → 0 ≤ p.2
  ilimit : ∀ p, I p → -1 ≤ p.2

structure Parallel (d : ℕ) (length : ℕ → ℕ) (S : ℕ → Site → Prop) : Prop where
  run : ∀ i : ℕ, i ≤ 4 → Run (0,i) (d,i) (length i+1) (S i)
  exclusive : ∀ i, i ≤ 4 → ∀ j, j ≤ 4 → ∀ p, S i p → S j p → i = j

namespace Pair
variable {O I : Site → Prop} {d m n : ℕ} (P : Pair O I d m n)
include P

theorem separate {i j : ℕ} (a : i ≤ 4) (b : j ≤ 4) (p : Site)
    (u : bank O I d i p) (v : bank O I d j p) : i = j := by
  have l : lower O p → 0 ≤ -p.2 := P.olimit (down p)
  have r : lower I p → -1 ≤ -p.2 := P.ilimit (down p)
  have s : upper O p → 0 ≤ p.2-4 := P.olimit (p.1,p.2-4)
  have t : upper I p → -1 ≤ p.2-4 := P.ilimit (p.1,p.2-4)
  have lo : lower O p → lower I p → False := P.sep (down p)
  have hi : upper O p → upper I p → False := P.sep (p.1,p.2-4)
  unfold bank at u v
  split_ifs at u v <;> grind only [rect]

theorem parallel :
    Parallel d (fun i => if i = 2 then d else if i = 1 ∨ i = 3 then n else m) (bank O I d) := by
  refine ⟨?_,fun _ a _ b => P.separate a b⟩
  intro i h
  have mid := Run.row 0 2 (show 0 < d+1 by omega)
  rw [show 0+↑(d+1:ℕ)-1 = (d:ℤ) by omega] at mid
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact P.outside.below
  · exact P.inside.below
  · exact mid
  · exact P.inside.above
  exact P.outside.above

end Pair
end SquareHP.Draw
