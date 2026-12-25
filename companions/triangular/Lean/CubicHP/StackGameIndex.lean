module

public import CubicHP.StackTernary

/-! Compute cell addresses for the two parts of the long-code data and separate edge and seed indices. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open Amplify LongCode
variable {U R B : Type} {k : U → R} {x : U → Tape}
  {V I : U → Type} {v : ∀ u, Numbering (V u)} {i : ∀ u, Numbering (I u)}
  {G : ∀ u, Game (V u) (I u) B} {e : ∀ u, I u}

def atIndex {V : U → Type} (v : ∀ u, Numbering (V u)) (a : ∀ u, V u) :=
  fun u => ((v u).idx (a u)).val

structure Edge (k : U → R) (x : U → Tape) {V I : U → Type}
    (v : ∀ u, Numbering (V u)) (G : ∀ u, Game (V u) (I u) B) (e : ∀ u, I u) : Prop where
  src : Count k x (atIndex v (fun u => (G u).src (e u)))
  dst : Count k x (atIndex v (fun u => (G u).dst (e u)))
  rel : Selects k x (fun u => (G u).rel (e u))

theorem split (b : Numbering B) (j : ∀ u, Fin (Game.rows (i u) b).n)
    (h : Count k x (fun u => (j u).val)) :
    Count k x (atIndex i (fun u => ((Game.rows (i u) b).idx.symm (j u)).1)) ∧
    Selects k x (fun u => ((Game.rows (i u) b).idx.symm (j u)).2) := by
  obtain ⟨a,c⟩ := Count.split_fixed (Game.seeds b) (n := fun u => (i u).n) (i := j) h
  refine ⟨a.congr ?_,c⟩
  intro u
  change _ = ((i u).idx ((i u).idx.symm (finProdFinEquiv.symm (j u)).1)).val
  rw [Equiv.apply_symm_apply]

theorem left (i : ∀ u, Numbering (I u)) (b : Numbering B)
    {a : ∀ u, V u} (n : Count k x (atIndex v a)) (p : LongCode.Word B) :
    Count k x (fun u => ((Game.cells (v u) (i u) b).idx (.inl (a u,p))).val) :=
  (Count.const k x (b.words.idx p).val).add ((Count.const k x b.words.n).mul n)

theorem right (b : Numbering B) (n : Count k x (fun u => (v u).n))
    (j : Count k x (atIndex i e)) (p : LongCode.Word (Pair B)) :
    Count k x (fun u => ((Game.cells (v u) (i u) b).idx (.inr (e u,p))).val) :=
  (n.mul (Count.const k x b.words.n)).add
    ((Count.const k x ((b.pair b).words.idx p).val).add
    ((Count.const k x (b.pair b).words.n).mul j))

end CubicHP.Machine.Stack.Games
