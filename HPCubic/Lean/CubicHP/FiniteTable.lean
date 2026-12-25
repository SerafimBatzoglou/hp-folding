module

public import CubicHP.SignedRow

/-! A fixed finite table on the stack machine. Each key has an
equality test. Finiteness applies to the shape, never to absolute
backbone times. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack LocalPlan

variable {U A B : Type} {x : U → Bits} {v : U → A} {w : U → B} {n : U → ℕ}

def Reads (x : U → Bits) (v : U → A) := ∀ a : A, Test x (fun u => v u = a)

theorem all_fixed [Fintype A] {p : U → A → Prop} (h : ∀ i, Test x (fun u => p u i)) :
    Test x (fun u => ∀ i, p u i) := by
  classical
  have aux (s : Finset A) : Test x (fun u => ∀ i ∈ s, p u i) := by
    induction s using Finset.induction_on with
    | empty => exact (Test.const x True).iff fun _ => by simp
    | @insert a s _ ih =>
      exact ((h a).and ih).iff fun _ => by simp
  exact (aux Finset.univ).iff fun _ => by simp

theorem Reads.pair (a : Reads x v) (b : Reads x w) :
    Reads x (fun u => (v u,w u)) := by
  rintro ⟨i,j⟩
  exact ((a i).and (b j)).iff fun _ => by simp

theorem Reads.pi [Fintype A] {f : U → A → B} (a : ∀ i, Reads x (fun u => f u i)) :
    Reads x f := by
  intro g
  exact (all_fixed (p := fun u i => f u i = g i) fun i => a i (g i)).iff
    fun _ => funext_iff.symm

theorem Reads.lookup [Fintype A] (a : Reads x v) (f : A → Bits) :
    Writes x (fun u => f (v u)) := by
  classical
  let read := fun l : List A => fun u =>
    if v u ∈ l then f (v u) else []
  have ok (l : List A) : Writes x (read l) := by
    induction l with
    | nil => exact (Writes.fixed _ []).congr fun _ => by simp [read]
    | cons c l ih =>
      apply ((a c).branch (Writes.fixed _ (f c)) ih).congr
      intro u
      by_cases e : v u = c <;> simp [e,read]
  exact (ok (Finset.univ : Finset A).toList).congr fun _ => by simp [read]

theorem Reads.number [Fintype A] (a : Reads x v) (f : A → ℕ) :
    Num x (fun u => f (v u)) := a.lookup (fun j => unary (f j))

theorem Num.capped (a : Num x n) (b : ℕ) : Reads x (fun u => cap b (n u)) := by
  intro j
  exact (Num.eq ((Num.lit _ b).minimum a) (Num.lit _ j.val)).iff fun _ =>
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem Num.residue (a : Num x n) (b : ℕ) :
    Reads x (fun u => (⟨n u % (b+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (b+1))) := by
  intro j
  exact ((a.mod (Num.lit _ (b+1))).eq (Num.lit _ j.val)).iff fun _ =>
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem Test.boolean {p : U → Prop} [∀ u, Decidable (p u)] (a : Test x p) :
    Reads x (fun u => decide (p u)) := by
  intro b
  cases b
  · exact a.neg.iff fun _ => by simp
  · exact a.iff fun _ => by simp

end CubicHP.Ratio.Cost
