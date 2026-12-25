module

public import FccHP.Advance

/-! Absolute packet addresses from the lengths of signed visits. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}
variable {A : EdgeGroup bits g p} {u v : Fin g × Fin p} {f : Fold w} {Z : Site}

def EdgeGroup.startAt (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ)
    (u : Fin g × Fin p) :=
  let L := seven bits pos
  let first := advance d o (fun i => L.sizeOfStrand (A.strands pos i)) u.1
  advance 0 first (fun j => L.sizeOfStrand (packet pos (A u.1 j))) u.2

theorem EdgeGroup.startAt_eq (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ)
    (u : Fin g × Fin p) : A.startAt pos o d u = A.address pos o d u := by
  simp only [startAt,sizeOfStrand_eq]
  rw [advance_eq d o (fun i => (seven bits pos).strand (A.strands pos i)),
    advance_eq 0 _ (fun j => printed pos (A u.1 j))]
  rfl

def Family.centerStart (D : Family bits p g) (pos : 0 < bits) :=
  let L := seven bits pos
  let ss := List.ofFn (D.centerList pos) ++ suffix pos p g
  L.sizeOfAssembly (gap bits p g) (List.ofFn (D.outerList pos) ++ ss) -
    L.sizeOfAssembly (gap bits p g) ss

theorem Family.centerStart_eq (D : Family bits p g) (pos : 0 < bits) :
    D.centerStart pos = D.split pos := by
  simp only [centerStart,sizeOfAssembly_eq,split,EdgeGroup.finish,Nat.zero_add]
  rfl

end FccHP.Seven
