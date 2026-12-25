module

public import FccHP.WalkRead

/-! Only an even original incidence can impose its old test. The equality tag checks symbol equality and all remaining cases accept. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize Power
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

theorem original_eq {n : ℕ} (A : System n) (x : Copy A.tests n)
    (a : Table.Symbol × Table.Symbol) :
    (Number.bit.id (Normalize.original A.src x a)).val =
      if x.val < A.tests * 2 then
        (if x.val%2 = 0 then Access.test (GraphTape.encode A) (x.val/2)
          (Materialize.pairs.id a).val else (Number.bit.id 1).val)
      else (Number.bit.id 1).val := by
  obtain ⟨y,rfl⟩ := (idx A.tests n).surjective x
  rw [Normalize.original,Equiv.symm_apply_apply]
  rcases y with ⟨i,_|_⟩|u
  · simp only [show (idx A.tests n (.inl (i,false))).val = 0+2*i.val from rfl]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),
      show (0+2*i.val)/2 = i.val by omega,Access.predicate,bit]
  · simp only [show (idx A.tests n (.inl (i,true))).val = 1+2*i.val from rfl]
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  rw [ite_eq_right (show ¬(idx A.tests n (.inr u)).val < A.tests * 2 from
    not_lt.mpr (Nat.le_add_right (A.tests*2) (finProdFinEquiv u).val))]

theorem original (p : Graph src B) (v : Value src (fun s => (z s).val))
    (a : Table.Symbol × Table.Symbol) :
    Code src Number.bit (fun s => Normalize.original (B s).src (z s) a) := by
  have two := constant src 2
  have one := constant src (Number.bit.id 1).val
  have r := ((v.mod two).eq (constant src 0)).choose (test p (v.div two) a) one
  exact ((v.lt (p.tests.mul two)).choose r one).congr fun s =>
    (original_eq (B s) (z s) a).symm

theorem rule (p : Graph src B) (v : Value src (fun s => (z s).val))
    (d : Tags) (a : Table.Symbol × Table.Symbol) :
    Code src Number.bit (fun s => Normalize.rule (B s).src (z s,d) a) := by
  obtain ⟨b,c,e,g,j⟩ := d
  cases b <;> cases c <;> cases e <;> cases g <;>
    first | exact Program.fixed src Number.bit 1
          | exact Program.fixed src Number.bit (if a.1 = a.2 then 1 else 0)
          | exact original (z := z) p v a

end FccHP.Motion
