module

public import CubicHP.Retention

/-! Polynomial-time access to the actual retained timestamps. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Retain

variable {U : Type} {x : U → Bits} {s : U → Word} {n m p : U → ℕ}

theorem Input.pool (a : Input x s) (b : Num x p) (i : Num x n) :
    Test x (fun u => Retain.pool (s u) (p u) (n u)) :=
  (a.isH i).and ((i.mod (Num.lit x 2)).eq b)

theorem Input.turn (a : Input x s) (i : Num x n) (j : Num x m) :
    Test x (fun u => Retain.turn (s u) (n u) (m u)) := by
  refine (a.pool (Num.lit x 0) i).and ((a.pool (Num.lit x 1) j).and ((i.lt j).and ?_))
  apply j.all (p := fun u t => n u < t → (s u)[t]? ≠ some Letter.H)
  intro V g y t src l
  exact ((i.via g src).lt l).imp (((a.via g src).isH l).neg)

theorem Input.held (a : Input x s) (b : Num x p) (i : Num x n) :
    Test x (fun u => Retain.held (s u) (p u) (n u)) := by
  have l := a.len.any (p := fun u j => Retain.turn (s u) (n u) j)
    (fun {_} g {_ _} src j => (a.via g src).turn (i.via g src) j)
  have r := a.len.any (p := fun u j => Retain.turn (s u) j (n u))
    (fun {_} g {_ _} src j => (a.via g src).turn j (i.via g src))
  have t := b.eq (Num.lit _ 0)
  apply ((t.and l).or (t.neg.and r)).iff
  intro u
  by_cases e : p u = 0 <;> simp [Retain.held,e]

theorem Input.pick (a : Input x s) (b : Num x p) (i : Num x n) :
    Test x (fun u => Retain.pick (s u) (p u) (n u)) := by
  have d := a.len.tallyOf (p := fun u => Retain.held (s u) (p u))
    (fun {_} g {_ _} src j => (a.via g src).held (b.via g src) j)
  have e := i.tallyOf (p := fun u => Retain.spare (s u) (p u)) (by
    intro V g y t src j
    exact ((a.via g src).pool (b.via g src) j).and (((a.via g src).held (b.via g src) j).neg))
  exact (a.pool b i).and ((a.held b i).or (e.lt (a.minorityCount.sub d)))

theorem Input.keep (a : Input x s) : Query x (fun u => Retain.keep (s u)) :=
  fun {_} g {_ _} src j => (a.via g src).pick (j.mod (Num.lit _ 2)) j

theorem Input.stamp (a : Input x s) (i : Num x n) :
    Num x (fun u => Retain.stamp (s u) (n u)) :=
  a.len.locate i a.keep

end CubicHP.Ratio.Cost
