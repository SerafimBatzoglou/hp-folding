module

public import FccHP.PortWire

/-! Read both unary outputs of a rotation row, in the exact order of the numbered vertex and port product. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

abbrev Pair := ℕ × ℕ
abbrev Map (n D : ℕ) := Equiv.Perm (Fin n × Fin D)
def nat (p : Fin n × Fin D) : Pair := (p.1.val,p.2.val)

def rows (f : Fin n → Pair) :=
  Series.join (fun i => endpoint (f i).1 (f i).2)

def fetch (a : Data) (j : ℕ) : Pair := (get a (j*2),get a (j*2+1))

theorem read (f : Fin n → Pair) (i : Fin n) : fetch (rows f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h : rows f = unaries (f 0).1 ++ (unaries (f 0).2 ++ rows (fun j : Fin n => f j.succ)) := by
      simp only [rows,Series.join,List.ofFn_succ,List.flatten_cons,endpoint,List.append_nil,
        List.append_assoc]
    rw [h,fetch]
    cases i using Fin.cases with
    | zero =>
      change (get _ 0,get _ 1) = _
      rw [Port.head,Port.tail _ 0,Port.head]
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,Port.tail _ (i.val*2+1),Port.tail _ (i.val*2),
        Port.tail _ (i.val*2+2),Port.tail _ (i.val*2+1)]
      exact ih _ i

def entries (G : Map n D) (z : Fin (n*D)) := nat (G (finProdFinEquiv.symm z))

def table (N : ℕ) (G : Map n D) := unaries N ++ (unaries n ++ rows (entries G))

def lookup (D : ℕ) (a : Data) (x d : ℕ) : Pair :=
  fetch a (d + D*x + 1)

theorem lookup_eq (N : ℕ) (G : Map n D) (p : Fin n × Fin D) :
    lookup D (table N G) p.1.val p.2.val = nat (G p) := by
  rw [lookup,table,fetch,Nat.succ_mul]
  generalize e : p.2.val + D*p.1.val = i
  rw [Port.tail _ (i*2+1),Port.tail _ (i*2),Port.tail _ (i*2+2),Port.tail _ (i*2+1),← e]
  change fetch (rows (entries G)) (finProdFinEquiv p).val = _
  rw [read,entries,Equiv.symm_apply_apply]

end FccHP.Rotation
