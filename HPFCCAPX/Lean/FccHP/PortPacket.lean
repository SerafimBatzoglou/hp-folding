module

public import FccHP.OccurrenceRoute

/-! Two unary fields code a vertex and port. Prepending the vertex count specifies a call to a rotation family. -/
@[expose] public section
namespace FccHP.Port
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def endpoint (i d : ℕ) := unaries i ++ (unaries d ++ [])
def packet (n i d : ℕ) := unaries n ++ endpoint i d

theorem head (i : ℕ) (a : Data) : get (unaries i ++ a) 0 = i := first a i
theorem tail (i j : ℕ) (a : Data) : get (unaries i ++ a) (j+1) = get a j := later a i j

theorem decode (i d : ℕ) :
    get (endpoint i d) 0 = i ∧ get (endpoint i d) 1 = d := by
  rw [endpoint,tail _ 0,head,head]
  exact ⟨rfl,rfl⟩

theorem unpack (n i d : ℕ) :
    get (packet n i d) 0 = n ∧ get (packet n i d) 1 = i ∧ get (packet n i d) 2 = d := by
  rw [packet,head,tail _ 0,tail _ 1]
  exact ⟨rfl,decode _ _⟩

theorem bound (C : Context S) (j : ℕ) :
    Num C 5 (fun s => boundary (C.u s) j) := by
  let M := fun s => (C.u s).length
  let T := fun x : Index M => x.2.val
  have z := (index C M).sum (((index (C.child M) T).read false).eq (const _ 0))
  exact (lengths C).1.sum (z.lt (const _ j))

theorem field (C : Context S) (j : ℕ) :
    Num C 6 (fun s => get (C.u s) j) :=
  ((bound C (j+1)).sub (bound C j)).sub (const C 1)

abbrev Fast (f : Data → Data) := Nonempty (TM0ComputableInPolyTime id id f)

def Routes {D : ℕ} (L : ∀ n, Equiv.Perm (Fin n × Fin D)) (F : Data → Data) :=
  ∀ n (x : Fin n) (d : Fin D),
    F (packet n x.val d.val) = endpoint (L n (x,d)).1.val (L n (x,d)).2.val

end FccHP.Port
