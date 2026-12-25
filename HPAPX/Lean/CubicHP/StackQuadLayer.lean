module

public import CubicHP.StackQuadRows

/-! Compute the terminal layer, then one full parent layer from all its numbered children. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Quad

open NPComplete.CookLevin
variable {A U R : Type} {k : U → R} {x : U → Tape}

variable {D : Jobs A} {a : U → A} {i j : U → ℕ}

theorem terminals (p : Programs D)
    (n : Count k x (fun u => D.level (a u))) (c : Count k x (fun u => 2^D.level (a u)))
    (inp : Fast k x (fun u => D.input (a u))) :
    Table k x (fun u => layer D (a u) (D.level (a u))) := by
  apply Table.ofFn (rowCount (D := D) (a := a) c n (fun _ => le_rfl))
  intro W f z j src idx
  let h := fun w => D.level (a (f w))
  have len : Count _ _ h := src.trans (n.pull f)
  have b := request p (a := fun w => a (f w)) len (src.trans (inp.pull f))
    len idx (fun _ => le_rfl)
  exact p.leaf (fun w => D.node (a (f w)) (h w) (j w).val)
    (fun w => by simp [D.atDepth,h]) b

def below {i : ℕ} (j : Fin (4^i)) (t : Fin 4) : Fin (4^(i+1)) :=
  ⟨4*j.val+t.val,by rw [pow_succ]; omega⟩

theorem inner (p : Programs D)
    (n : Count k x (fun u => D.level (a u))) (c : Count k x (fun u => 2^D.level (a u)))
    (inp : Fast k x (fun u => D.input (a u)))
    (b : Count k x i) (lt : ∀ u, i u < D.level (a u))
    (l : Table k x (fun u => layer D (a u) (i u+1))) :
    Table k x (fun u => layer D (a u) (i u)) := by
  apply Table.ofFn (rowCount (D := D) (a := a) c b (fun u => (lt u).le))
  intro W f z j src idx
  let parent := fun w => D.node (a (f w)) (i (f w)) (j w).val
  have level : Count _ _ (fun w => D.level (a (f w))) := src.trans (n.pull f)
  have size : Count _ _ (fun w => i (f w)) := src.trans (b.pull f)
  have y := request p (a := fun w => a (f w)) level (src.trans (inp.pull f))
    size idx (fun w => (lt (f w)).le)
  have pos (w : W) : 0 < D.level (parent w) := by
    simp only [parent,D.atDepth]
    exact Nat.sub_pos_of_lt (lt (f w))
  apply p.up parent pos
    ((level.sub size).congr fun _ => (D.atDepth ..).symm) y
  intro t
  have l' := Table.trans src (l.pull f)
  apply (Table.get (y := fun w q => D.answer (D.node (a (f w)) (i (f w)+1) q.val))
    l' (fun w => below (j w) t) (((Count.const _ _ 4).mul idx).add (.const _ _ t.val))).congr
  intro w
  exact congrArg D.answer (D.descend ..)

end CubicHP.Machine.Stack.Quad
