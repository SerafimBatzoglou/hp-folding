module

public import SquareFold.RowArg

/-! One Bellman update on a unary value table, plus recovery of the
best predecessor or terminal code from such a table. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack
variable {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {i j h : U → ℕ} {K : ℕ} {v : U → ℕ → ℕ}

abbrev Layer (k : U → R) (x : U → Tape) (w : U → Word) (K : ℕ) (h : U → ℕ) :=
  Values k x (fun u => Code.size (w u) K) (fun u => (Code.graph (w u) K).value (h u))

theorem initial (bits : Fast k x (fun u => input (w u))) (K : ℕ) :
    Layer k x w K (fun _ => 0) := by
  have len := inputSize bits
  apply Table.ofFn (width len K).succ
  intro V g y i src idx
  have a := row (w := w ∘ g) (src.trans (len.pull g)) idx K
  exact Count.choose a.start (Count.const _ _ 1) (Count.const _ _ 0)

theorem offer (bits : Fast k x (fun u => input (w u)))
    (tab : Values k x (fun u => Code.size (w u) K) v) (l : Count k x i)
    (b : ∀ u, i u ≤ Code.size (w u) K) (r : Count k x j) :
    Count k x (fun u => (Code.graph (w u) K).offer (v u) (j u) (i u)) := by
  have len := inputSize bits
  have old := Values.read tab l b
  have a := row len l K
  have d := row len r K
  have pass := Check.bit (d.proper.andBits (a.step d))
  have ok := (Check.lt (Count.const k x 0) old).both pass
  exact ok.choose (old.add (a.weight d bits)) (Count.const _ _ 0)

theorem parent (bits : Fast k x (fun u => input (w u))) (tab : Layer k x w K h)
    (r : Count k x j) :
    Count k x (fun u => (Code.graph (w u) K).parent (h u) (j u)) := by
  apply argmax (width (inputSize bits) K) (fun u =>
    (Code.graph (w u) K).offer ((Code.graph (w u) K).value (h u)) (j u))
  intro V g y i src idx b
  exact offer (w := w ∘ g) (j := j ∘ g) (src.trans (bits.pull g))
    (Values.copy tab g src) idx b (src.trans (r.pull g))

theorem update (bits : Fast k x (fun u => input (w u))) (tab : Layer k x w K h) :
    Layer k x w K (fun u => h u+1) := by
  apply Table.ofFn (width (inputSize bits) K).succ
  intro V g y j src idx
  have data : Layer (fun u => k (g u)) y (w ∘ g) K (h ∘ g) := Values.copy tab g src
  have word := src.trans (bits.pull g)
  have c := parent (w := w ∘ g) word data idx
  exact offer (w := w ∘ g) word data c (fun _ => (arg_lt _ (Code.graph _ _).pos).le) idx

theorem winner (bits : Fast k x (fun u => input (w u))) (tab : Layer k x w K h) :
    Count k x (fun u => (Code.graph (w u) K).winner (h u)) := by
  have n := inputSize bits
  apply argmax (width n K) (fun u => (Code.graph (w u) K).finalValue (h u))
  intro V g y i src idx b
  have d := row (w := w ∘ g) (src.trans (n.pull g)) idx K
  exact Count.choose d.finish (Values.read (Values.copy tab g src) idx b) (Count.const _ _ 0)

end SquareFold.Sweep.Time
