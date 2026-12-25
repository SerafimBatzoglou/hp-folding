module

public import FccHP.AccessGraph

/-! Fixed scratch bounds for the five lookups. A query can be embedded in another loop. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

theorem size (C : Context S) :
    Num C 6 (fun s => arity (C.a s)) ∧ Num C 6 (fun s => names (C.a s)) ∧
    Num C 6 (fun s => edges (C.a s)) :=
  ⟨root (const C 0),root (const C 1),root (const C 2)⟩

theorem starts (C : Context S) :
    Num C 11 (fun s => base (C.a s)) ∧ Num C 11 (fun s => addresses (C.a s)) ∧
    Num C 16 (fun s => table (C.a s)) := by
  obtain ⟨p,_,q⟩ := size C
  have z := count (const C 0) ((const C 3).add (q.add q))
  have h : Num C 11 (fun s => base (C.a s)) := z.congr (fun _ => by rw [List.drop_zero]; rfl)
  have g := h.add (q.mul (const C 256))
  exact ⟨h,g,locate g p⟩

variable {I J : S → ℕ}

theorem leftCost (p : Num C k I) :
    Num C (max 6 (k+5)) (fun s => lhs (C.a s) (I s)) :=
  (root ((const C 3).add p)).widen (by omega)

theorem rightCost (p : Num C k I) :
    Num C (max 11 (k+6)) (fun s => rhs (C.a s) (I s)) :=
  (root ((const C 3).add ((size C).2.2.add p))).widen (by omega)

theorem inputCost (p : Num C k I) :
    Num C (max 16 (k+4)) (fun s => input (C.a s) (I s)) :=
  (query (starts C).2.1 p).widen (by omega)

theorem testCost (p : Num C k I) (q : Num C b J) :
    Num C (max 11 (max (k+1) (b+2))) (fun s => test (C.a s) (I s) (J s)) :=
  ((((starts C).1.add ((p.mul (const C 256)).add q))).read true).widen (by omega)

theorem readingCost (p : Num C k I) (q : Num C b J) :
    Num C (max 16 (max (k+1) (b+2))) (fun s => observe (C.a s) (I s) (J s)) :=
  (((starts C).2.2.add ((p.mul (const C 16)).add q)).read true).widen (by omega)
end FccHP.Access
