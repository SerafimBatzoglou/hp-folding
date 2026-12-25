module

public import FccHP.IdleParity

/-! Addresses for every packet within one consecutive family of
edge strands. Offsets include inter-strand separators only. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}

abbrev printed (pos : 0 < bits) (act : Actions bits) :=
  (seven bits pos).strand (packet pos act)

abbrev EdgeGroup (bits g p : ℕ) := Fin g → Fin p → Actions bits

namespace EdgeGroup
variable (A : EdgeGroup bits g p)

def strands (A : EdgeGroup bits g p) (pos : 0 < bits) (i : Fin g) :=
  stream (fun j => packet pos (A i j))

def piece (A : EdgeGroup bits g p) (pos : 0 < bits) (k : Fin g × Fin p) :=
  printed pos (A k.1 k.2)

def strandOff (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ) :=
  offsets d o (fun i => (seven bits pos).strand (A.strands pos i))

def address (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ) (k : Fin g × Fin p) :=
  offsets 0 (A.strandOff pos o d k.1) (fun j => printed pos (A k.1 j)) k.2

def finish (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ)
    (ss : List (List (Tag (period bits)))) :=
  o + ((seven bits pos).assemble d (List.ofFn (A.strands pos) ++ ss)).length -
    ((seven bits pos).assemble d ss).length

theorem divide (ss : List (List (Tag (period bits))))
    (h : Enclosed w o ((seven bits pos).assemble d (List.ofFn (A.strands pos) ++ ss))) :
    let a := A.finish pos o d ss
    o ≤ a ∧ a+((seven bits pos).assemble d ss).length =
      o+((seven bits pos).assemble d (List.ofFn (A.strands pos) ++ ss)).length ∧
      Divide w o a (A.piece pos) (A.address pos o d) ∧
      Enclosed w a ((seven bits pos).assemble d ss) := by
  obtain ⟨a,le,eq,layout,tail⟩ := divide_group (A.strands pos) ss h
  have endEq : A.finish pos o d ss = a := by unfold finish; omega
  rw [endEq]
  refine ⟨le,eq,?_,tail⟩
  exact layout.refine (fun i j => printed pos (A i j))
    (sub := fun i => offsets 0 (A.strandOff pos o d i) (fun j => printed pos (A i j)))
    (fun i => divide_stream (fun j => packet pos (A i j)) (layout.enclosed i))

end EdgeGroup
end FccHP.Seven
