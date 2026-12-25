module

public import FccHP.SeriesColumns

/-! A single gate only needs its two wire numbers and four Boolean values. The column format introduces no numerical encoding of an entire row. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

open Flat

variable {C : Context S} {x y : S → ℕ} {op : S → Bool → Bool → Bool}

theorem gate (p : Num C n x) (q : Num C n y)
    (r : ∀ a b, Num C n (fun s => (op s a b).toNat)) (h : 1 ≤ n) (l : n < 50) :
    Columns C n 53 (fun s => [⟨x s,y s,op s⟩]) := by
  intro j
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases j with
  | left => exact (unary p l).widen (by omega) (by decide)
  | right => exact (unary q l).widen (by omega) (by decide)
  | op =>
    have a (i j : Bool) : Word C 0 50 (fun s => [op s i j]) :=
      (one (g := fun s => op s i j) (r i j)).widen le_rfl (by omega)
    have b := (a false false).append (a false true) (by decide)
    have c := b.append (a true false) (by decide)
    exact (c.append (a true true) (by decide)).widen h le_rfl

theorem simple (p : Num C n x) (q : Num C n y)
    (o : Bool → Bool → Bool) (h : 1 ≤ n) (l : n < 50) :
    Columns C n 53 (fun s => [⟨x s,y s,o⟩]) :=
  gate (op := fun _ => o) p q (fun a b => (const C (o a b).toNat).widen (Nat.zero_le _)) h l

theorem Num.prev (p : Num C b x) (q : Num C b y) :
    Num C (b+2) (fun s => Flat.prev (x s) (y s)) := by
  have g := ((p.add q).sub (const C 1)).mul ((const C 0).lt q)
  refine (g.widen (by omega : _ ≤ b+2)).congr ?_
  intro s
  by_cases h : y s = 0
  · simp [Flat.prev,flag,h]
  simp [Flat.prev,flag,h,Nat.pos_of_ne_zero h]

end FccHP.Series
