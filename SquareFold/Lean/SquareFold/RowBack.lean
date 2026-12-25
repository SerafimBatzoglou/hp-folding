module

public import SquareFold.RowForward

/-! Backtrack by recomputing earlier value tables. This saves having
to carry a table of paths through the forward iteration. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

namespace Network

def back (g : Network) (H : ℕ) : ℕ → ℕ
  | 0 => g.winner H
  | i+1 => g.parent (H-(i+1)) (back g H i)

theorem back_lt (g : Network) (H i : ℕ) : g.back H i < g.width := by
  cases i <;> rw [back] <;> exact arg_lt _ g.pos

theorem follows (g : Network) (H i y : ℕ) (b : i+y ≤ H) :
    g.path (H-i) (g.back H i) y = g.solve H y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega),show H-i = H-(i+1)+1 by omega]
    conv => rhs; rw [path,ite_eq_left (by omega)]
    rfl

theorem back_eq (g : Network) {H y : ℕ} (b : y ≤ H) :
    g.back H (H-y) = g.solve H y := by
  have e := g.follows H (H-y) y (by omega)
  rwa [show H-(H-y) = y by omega,path_last] at e

end Network

namespace Time

variable {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {h i y : U → ℕ}

theorem backtrack (bits : Fast k x (fun u => input (w u))) (K : ℕ)
    (length : Count k x h) (steps : Count k x i) :
    Count k x (fun u => (Code.graph (w u) K).back (h u) (i u)) := by
  let a := fun u j => unary ((Code.graph (w u) K).back (h u) j)
  apply Fast.fold (a := a) steps (winner bits (forward bits K length))
  · exact (width (inputSize bits) K).bound.range fun _ _ _ => (Network.back_lt _ _ _).le
  have state : Count (tag k i) (fun v => argument x a v.1 v.2.val)
      (fun v => (Code.graph (w v.1) K).back (h v.1) v.2.val) :=
    Advance.state k x i a
  have idx := Advance.index k x i a
  have rem := (length.atStep (s := a) i).sub idx.succ
  have data := bits.atStep (s := a) i
  exact parent data (forward data K rem) state

theorem trace_row (bits : Fast k x (fun u => input (w u))) (K : ℕ)
    (level : Count k x y) (b : ∀ u, y u ≤ side (w u)) :
    ReadRow k x w (fun u => Code.rows (w u) K (Code.search (w u) K) (y u)) := by
  have n := inputSize bits
  have H := extent n
  have c : Count k x (fun u => Code.search (w u) K (y u)) :=
    (backtrack bits K H (H.sub level)).congr fun u => Network.back_eq _ (b u)
  exact row n c K

end Time
end SquareFold.Sweep
