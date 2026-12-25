module

public import CubicHP.StackSupplySuffix

/-! Binary operations on pending dimer widths and the completed suffix. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

def Series (k : U → R) (x : U → Tape) (l : U → List ℕ) :=
  Table k x (fun u => (l u).map unary)

variable {l r : U → List ℕ} {n : U → ℕ}

theorem Series.append (a : Series k x l) (b : Series k x r) :
    Series k x (fun u => l u ++ r u) :=
  (Table.append a b).congr fun _ => List.map_append.symm

theorem Series.single (a : Count k x n) : Series k x (fun u => [n u]) :=
  Table.single a

theorem Series.cons (a : Series k x l) (b : Count k x n) :
    Series k x (fun u => n u :: l u) := (Series.single b).append a

theorem Series.passes (a : Series k x l) : Series k x (fun u => CubicHP.passes (l u)) := by
  have s := Series.single (Count.const k x 1)
  have b : Series k x (fun u => (l u).reverse) :=
    (Table.reverse a).congr fun _ => List.map_reverse.symm
  exact ((((a.append s).append b).append s).append a)

variable {s : U → Tail} {a : U → Gate}

theorem finish (h : Fast k x (fun u => (s u).bits)) :
    Series k x (fun u => (s u).finish) :=
  (Series.passes (l := fun u => (s u).pending) h.first).append h.second

theorem feed (h : Fast k x (fun u => (s u).bits)) (p : Fast k x (fun u => gate (a u))) :
    Fast k x (fun u => ((s u).feed (a u)).bits) := by
  have yes := (finish (s := s) h).cons (Count.const k x 2)
  have no : Series k x (fun u => (a u).width :: (s u).pending) :=
    Series.cons (l := fun u => (s u).pending) h.first p.second
  apply (p.first.guard ((Fast.const k x (widths [])).pair yes) (Fast.pair no h.second)).congr
  intro u
  cases e : (a u).hit <;> simp only [Tail.feed,e,Bool.false_eq_true,ite_false,ite_true] <;> rfl

end CubicHP.Machine.Stack.Weave
