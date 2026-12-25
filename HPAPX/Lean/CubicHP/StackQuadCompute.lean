module

public import CubicHP.StackQuadLayer

/-! Discharge bounded-depth four-way recursion by one reverse table fold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Quad

open NPComplete.CookLevin
variable {A U R : Type} {k : U → R} {x : U → Tape}

variable {D : Jobs A} {a : U → A} {i j : U → ℕ}

theorem compute (p : Programs D)
    (n : Count k x (fun u => D.level (a u))) (c : Count k x (fun u => 2^D.level (a u)))
    (inp : Fast k x (fun u => D.input (a u))) :
    Fast k x (fun u => D.answer (a u)) := by
  let h := fun u => D.level (a u)
  let s := fun u i => tableBits (layer D (a u) i)
  have back : Retreat k x h s := by
    have r := Fast.refl (fun v : Earlier h => k v.1) (fun v =>
      pairBits (x v.1) (pairBits (unary v.2.val) (s v.1 (v.2.val+1))))
    exact inner p (a := fun v : Earlier h => a v.1) (i := fun v => v.2.val)
      (r.first.trans (n.pull Sigma.fst)) (r.first.trans (c.pull Sigma.fst))
      (r.first.trans (inp.pull Sigma.fst)) r.second.first (fun v => v.2.isLt) r.second.second
  have root : Table k x (fun u => layer D (a u) 0) :=
    Fast.reverseFold (s := s) n (terminals p (a := a) n c inp)
      (layerSpace (D := D) (a := a) c inp) back
  exact Table.get (y := fun u (_ : Fin (4^0)) => D.answer (a u)) root
    (fun _ => ⟨0,by decide⟩) (.const _ _ 0)

end CubicHP.Machine.Stack.Quad
