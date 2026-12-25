module

public import FccHP.RotationPad

/-! Use the same completed table for all indexed reads, including reads in the surplus block. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def query (D : ℕ) (a : Data) (x d : ℕ) :=
  pad D (get a 0) (get a 1) (lookup D a) (x,d)

theorem query_eq (h : 1 < q^8) (H : Seed q) (p : Fin n × Fin (q^8*q^4)) :
    query (q^4) (table n (Expander.tower H (Nat.clog (q^8) n))) p.1.val p.2.val =
      nat (Expander.allSizes h (Expander.tower H) n p) := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  rw [query,(fields _ _).1,(fields _ _).2,Expander.allSizes, dite_eq_left hn]
  exact pad_eq _ _ _ (lookup_eq n _) p

variable {X Y : S → ℕ}

theorem queryCost (h : 0 < D) (p : Num C 6 X) (r : Num C 6 Y) :
    Cost C 26 (fun s => query D (C.a s) (X s) (Y s)) := by
  have n := root (const C 0)
  have m := root (const C 1)
  have i := p.add (n.mul (r.divConst h))
  have j := r.modConst h
  have e := lookupCost D i j
  have u := GraphRow.division e.1 n
  have a := e.1.sub (n.mul u)
  have b := e.2.add ((const C D).mul u)
  have z := i.lt m
  refine ⟨?_,?_⟩
  · refine ((z.choose a (p.widen (by decide))).widen (by decide : _ ≤ 26)).congr ?_
    intro s
    by_cases w : X s + get (C.a s) 0 * (Y s / D) < get (C.a s) 1 <;>
      simp only [query,pad,unpack,pack,w,↓reduceIte,Nat.mod_eq_sub_mul_div]
  refine ((z.choose b (r.widen (by decide))).widen (by decide : _ ≤ 26)).congr ?_
  intro s
  by_cases w : X s + get (C.a s) 0 * (Y s / D) < get (C.a s) 1 <;>
    simp only [query,pad,unpack,pack,w,↓reduceIte]

end FccHP.Rotation
