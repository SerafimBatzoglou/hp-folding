module

public import CubicHP.StackLiterals

/-! Separate the varying test index from the fixed binary pattern and chain position. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Literals

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {d : ℕ} {T : ∀ u, Tests (l u) (m u) d} {j : ∀ u, Fin (l u)}

structure Access (k : U → R) (x : U → Tape) {l m : U → ℕ}
    (T : ∀ u, Tests (l u) (m u) d) (j : ∀ u, Fin (l u)) : Prop where
  addr : ∀ i, Count k x (fun u => ((T u).address (j u) i).val)
  test : ∀ w, Fast k x (fun u => [(T u).accepts (j u) w])

def positions (d : ℕ) : Numbering (Constraint.Row d) :=
  ⟨2+d,finSumFinEquiv⟩

def patterns (d : ℕ) : Numbering (Assignment d) :=
  ⟨2^d,finFunctionFinEquiv⟩

theorem unpack (i : ∀ u, Fin (l u * Constraint.factor d)) (h : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (number.symm (i u)).1.1.val) ∧
    Selects k x (fun u => (number.symm (i u)).1.2) ∧
    Selects k x (fun u => (number.symm (i u)).2) := by
  let v := fun u => (finCongr (Nat.mul_assoc (l u) (2^d) (2+d))).symm (i u)
  obtain ⟨a,b⟩ := Count.split_fixed (positions d) (n := fun u => l u * 2^d) (i := v) h
  obtain ⟨c,e⟩ := Count.split_fixed (patterns d) (n := l)
    (i := fun u => (finProdFinEquiv.symm (v u)).1) a
  exact ⟨c,e,b⟩

theorem Access.literal (h : Access k x T j)
    (vars : Count k x m) (idx : Count k x (fun u => (j u).val))
    {w : U → Assignment d} {r : U → Constraint.Row d}
    (s : Selects k x w) (t : Selects k x r) (a : Fin 3) :
    Count k x (fun u => (Constraint.literal (T u) (j u,w u) (r u) a).1.val) :=
  s (fun u b => unary (Constraint.literal (T u) (j u,b) (r u) a).1.val)
    (fun b => t (fun u y => unary (Constraint.literal (T u) (j u,b) y a).1.val)
      (address (T := T) (j := j) vars idx h.addr h.test b · a))

theorem Access.signs (h : Access k x T j) {w : U → Assignment d} {r : U → Constraint.Row d}
    (s : Selects k x w) (t : Selects k x r) :
    Selects k x (fun u a => (Constraint.literal (T u) (j u,w u) (r u) a).2) := by
  have e := s.bind (f := fun u b => (T u).accepts (j u) b)
    (fun i => Selects.bit (h.test i))
  simp only [sign_eq]
  exact (s.pair (t.pair e)).map fun z => sign z.1 z.2.1 z.2.2

end CubicHP.Machine.Stack.Literals
