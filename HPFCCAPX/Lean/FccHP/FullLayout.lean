module

public import FccHP.FirstMiddle

/-! The ordered AB, BC, AC and idle groups of one compiler output.
The proof also applies to empty arrays. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}

abbrev Inner (g p : ℕ) := Fin g × Fin p
abbrev Side (g p : ℕ) := Fin (2*g) × Fin p

namespace Family
variable (D : Family bits p g)

def labels (D : Family bits p g) (k : Side g p) := D.outer k.1 k.2
def pair (D : Family bits p g) (k : Inner g p) := D.ac k.1 k.2

def sides (D : Family bits p g) : EdgeGroup bits (2*g) p := fun i j => (D.outer i j).role
def middle (D : Family bits p g) : EdgeGroup bits g p := D.centerRole

abbrev gap (bits p g : ℕ) := spacing bits p g - 1

def suffix (pos : 0 < bits) (p g : ℕ) := List.replicate (7*g) (idleList pos p)

def split (D : Family bits p g) (pos : 0 < bits) :=
  D.sides.finish pos 0 (gap bits p g) (List.ofFn (D.centerList pos) ++ suffix pos p g)

def stop (D : Family bits p g) (pos : 0 < bits) :=
  D.middle.finish pos (D.split pos) (gap bits p g) (suffix pos p g)

structure Layout (D : Family bits p g) (pos : 0 < bits) (w : Word) : Prop where
  sides : Placed pos w 0 (D.split pos) (gap bits p g) D.sides
  middle : Placed pos w (D.split pos) (D.stop pos) (gap bits p g) D.middle
  idle : ∀ x : Idx w, D.stop pos ≤ x.val → Center x → ∀ s,
    ¬ HasArm (seven bits pos) x (calendar bits pos s)

theorem layout (pos : 0 < bits) : D.Layout pos (D.word pos) := by
  have h : Enclosed (D.word pos) 0
      ((seven bits pos).assemble (gap bits p g)
        (List.ofFn (D.outerList pos) ++ List.ofFn (D.centerList pos) ++ suffix pos p g)) :=
    Enclosed.all _
  rw [List.append_assoc] at h
  obtain ⟨_,eq1,first,tail⟩ := D.sides.divide (List.ofFn (D.centerList pos) ++ suffix pos p g) h
  obtain ⟨_,eq2,second,last⟩ := D.middle.divide (suffix pos p g) tail
  refine ⟨first,second,?_⟩
  intro x low mid s
  refine idle_suffix last low ?_ mid s
  erw [eq2,eq1,← List.append_assoc,Nat.zero_add]
  exact x.isLt

end Family
end FccHP.Seven
