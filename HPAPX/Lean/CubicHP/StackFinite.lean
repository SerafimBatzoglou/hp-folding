module

public import CubicHP.StackAllSizes

/-! Selection from a fixed finite family of programs, including selection by a whole function table. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R A B : Type} {k : U → R} {x : U → Tape}

/-- Select any one of a fixed collection of programs by a computed value. -/
def Selects (k : U → R) (x : U → Tape) (a : U → A) :=
  ∀ f : U → A → Tape, (∀ i, Fast k x (fun u => f u i)) → Fast k x (fun u => f u (a u))

namespace Selects
variable {a : U → A}

theorem const (k : U → R) (x : U → Tape) (i : A) : Selects k x (fun _ => i) :=
  fun _ h => h i

theorem bind (h : Selects k x a) {f : U → A → B}
    (b : ∀ i, Selects k x (fun u => f u i)) : Selects k x (fun u => f u (a u)) :=
  fun g y => h (fun u i => g u (f u i)) (fun i => b i g y)

theorem map (h : Selects k x a) (f : A → B) : Selects k x (fun u => f (a u)) :=
  h.bind (f := fun _ => f) fun i => const k x (f i)

theorem pair (h : Selects k x a) {b : U → B} (g : Selects k x b) :
    Selects k x (fun u => (a u,b u)) :=
  h.bind (f := fun u i => (i,b u)) fun i => g.map (Prod.mk i)

theorem bit {b : U → Bool} (h : Fast k x (fun u => [b u])) : Selects k x b := by
  intro f t
  apply (h.guard (t true) (t false)).congr
  intro u
  cases b u <;> rfl

theorem of_count (r : Numbering A) (h : Count k x (fun u => (r.idx (a u)).val)) :
    Selects k x a := by
  intro f t
  let g := fun (u : U) (j : ℕ) => if (r.idx (a u)).val < j then f u (a u) else []
  have q (j : ℕ) (hj : j ≤ r.n) : Fast k x (fun u => g u j) := by
    induction j with
    | zero => simpa [g] using Fast.const k x []
    | succ j ih =>
      let i : Fin r.n := ⟨j,hj⟩
      apply ((h.eq (.const k x j)).guard (t (r.idx.symm i)) (ih (by omega))).congr
      intro u
      by_cases e : (r.idx (a u)).val = j
      · have v : r.idx.symm i = a u := r.idx.symm_apply_eq.mpr (Fin.ext e.symm)
        simp [g,v,e]
      · have same : (r.idx (a u)).val < j+1 ↔ (r.idx (a u)).val < j := by omega
        simp [g,same,e]
  exact (q r.n le_rfl).congr fun u => ite_eq_left (r.idx (a u)).isLt

theorem value (h : Selects k x a) (f : A → ℕ) : Count k x (fun u => f (a u)) :=
  h (fun _ i => unary (f i)) fun _ => Fast.const k x _

theorem truth (h : Selects k x a) (f : A → Bool) : Fast k x (fun u => [f (a u)]) :=
  h (fun _ i => [f i]) fun _ => Fast.const k x _

theorem pull {V : Type} (h : Selects k x a) (f : V → U)
    (t : Numbering A) {z : V → Tape}
    (y : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Selects (fun v => k (f v)) z (fun v => a (f v)) :=
  of_count t (y.trans ((h.value (fun i => (t.idx i).val)).pull f))

theorem assemble [Finite A] [Inhabited B] {y : U → A → B}
    (h : ∀ i, Selects k x (fun u => y u i)) : Selects k x y := by
  classical
  let := Fintype.ofFinite A
  let v := fun (s : Finset A) u i => if i ∈ s then y u i else default
  have g (s : Finset A) : Selects k x (v s) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [v] using const k x (fun _ : A => (default : B))
    | @insert j s _ ih =>
      have e : v (insert j s) = fun u => Function.update (v s u) j (y u j) := by
        funext u i
        by_cases eq : i = j <;> simp [v,eq]
      rw [e]
      exact (ih.pair (h j)).map fun p => Function.update p.1 j p.2
  simpa [v] using g Finset.univ

end Selects

end CubicHP.Machine.Stack
