module

public import CubicHP.StackSetup

/-! Concatenable, self-delimiting records with a unary row count. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def records : List Tape → Tape
  | [] => []
  | a :: l => pairBits a (records l)

def tableBits (l : List Tape) := pairBits (unary l.length) (records l)

theorem records_append (l r : List Tape) :
    records (l ++ r) = records l ++ records r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,records,records,ih]
    induction a with
    | nil => rfl
    | cons b a e => rw [pair_cons,pair_cons,e]; rfl

theorem records_drop (l : List Tape) (i : ℕ) : (records (l.drop i)).length ≤ (records l).length := by
  have e := records_append (l.take i) (l.drop i)
  rw [List.take_append_drop] at e
  exact e ▸ (by simp)

theorem records_bound (l : List Tape) (w : ℕ) (h : ∀ a ∈ l, a.length ≤ w) :
    (records l).length ≤ l.length * (2*w+1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have u := ih (fun b e => h b (List.mem_cons_of_mem _ e))
    have v := h a (List.mem_cons_self)
    rw [records,pairBits_length,List.length_cons,Nat.succ_mul l.length]
    omega

variable {U V R : Type} {k : U → R} {x : U → Tape} {l r : U → List Tape}

def Table (k : U → R) (x : U → Tape) (l : U → List Tape) :=
  Fast k x (fun u => tableBits (l u))

theorem Table.make (a : Count k x (fun u => (l u).length))
    (b : Fast k x (fun u => records (l u))) : Table k x l :=
  Fast.pair a b

theorem Table.len (h : Table k x l) : Count k x (fun u => (l u).length) := Fast.first h

theorem Table.data (h : Table k x l) : Fast k x (fun u => records (l u)) := Fast.second h

theorem Table.pull (h : Table k x l) (f : V → U) :
    Table (fun v => k (f v)) (fun v => x (f v)) (fun v => l (f v)) := Fast.pull h f

theorem Table.nil (k : U → R) (x : U → Tape) : Table k x (fun _ => []) :=
  Fast.const _ _ _

theorem Table.single {y : U → Tape} (h : Fast k x y) : Table k x (fun u => [y u]) :=
  .make (.const k x 1) (h.pair (.const k x []))

theorem Table.append (a : Table k x l) (b : Table k x r) :
    Table k x (fun u => l u ++ r u) :=
  .make ((a.len.add b.len).congr fun _ => List.length_append.symm)
    ((a.data.append b.data).congr fun _ => (records_append _ _).symm)

end CubicHP.Machine.Stack
