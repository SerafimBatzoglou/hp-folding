module

public import FccHP.AccessUnary

/-! Bounded-sum implementations of indexed reads on the second input. The index and the starting offset may both depend on the input. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

variable {R J : S → ℕ}

theorem count (o : Num C k R) (q : Num C b J) :
    Num C (max (max k 1+2) (b+1)+2) (fun s => boundary ((C.a s).drop (R s)) (J s)) := by
  let M := fun s => (C.a s).length - R s
  let T := fun x : Index M => x.2.val
  have p := ((o.lift M).lift T).add (index (C.child M) T)
  have a := (index C M).sum ((p.read true).eq (const _ 0))
  have w := ((lengths C).2.sub o).sum (a.lt (q.lift M))
  refine (w.widen (by omega : _ ≤ max (max k 1+2) (b+1)+2)).congr ?_
  intro s
  have e (u : Data) {m : ℕ} (h : u.length = m) :
      boundary u (J s) = ∑ i : Fin m, flag (zeros u i.val < J s) := by
    subst m
    rfl
  rw [e _ List.length_drop]
  simp only [zeros,cell,Context.child,List.getElem?_drop,↓reduceIte]

theorem locate (o : Num C k R) (q : Num C b J) :
    Num C (max (max k 1+2) (b+1)+3) (fun s => offset (C.a s) (R s) (J s)) :=
  (o.add (count o q)).widen (by omega)

theorem query (o : Num C k R) (q : Num C b J) :
    Num C (max (max k 1+2) (b+1)+3) (fun s => get ((C.a s).drop (R s)) (J s)) := by
  have w := count o (q.add (const C 1))
  exact ((w.sub (count o q)).sub (const _ 1)).widen (by omega)

theorem root (q : Num C b J) :
    Num C (max 3 (b+1)+3) (fun s => get (C.a s) (J s)) := by
  refine (query (const C 0) q).congr ?_
  intro s
  rw [List.drop_zero]
end FccHP.Access
