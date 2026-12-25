module

public import SquareFold.Statement

/-! State the end result on actual Boolean input and output tapes. -/
@[expose] public section
namespace SquareFold.Bits
open SquareHP CubicHP.Machine NPComplete.CookLevin

def word (s : List Bool) : Word := s.map (fun b => if b then .H else .P)

theorem back (s : List Bool) : input (word s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> exact congrArg (List.cons _) ih

theorem all_words (w : Word) : word (input w) = w := input_injective (back _)

def decode (s out : List Bool) := Binary.decode (word s) (out.map finTwoEquiv.symm)

theorem read_binary (s : List Bool) (x : CubicHP.BinarySource.Candidate) :
    decode s (binary x) = Binary.decode (word s) x := by
  simp [decode,binary,List.map_map,Function.comp_def]

def attainable (w : Word) (k : ℕ) : Prop :=
  ∃ q, legal w q ∧ contacts w q = k

theorem greatest (w : Word) :
    attainable w (optimum w) ∧ ∀ k, attainable w k → k ≤ optimum w := by
  refine ⟨⟨_,walk_ok (best_exists w).choose,contacts_score _⟩,?_⟩
  rintro k ⟨q,h,rfl⟩
  exact (contacts_score (asFold q h)).le.trans (asFold q h).le_optimum

/-- The machine reads one Boolean per letter and writes three per step.
An empty input or a singleton has an empty direction list. -/
def Guarantee : Prop :=
  ∃ algorithm : List Bool → List Bool,
    Nonempty (TM0ComputableInPolyTime id id algorithm) ∧
    ∀ s, (algorithm s).length = 3*(s.length-1) ∧
      ∃ f : Fold (word s), decode s (algorithm s) = some f ∧ legal (word s) f.pos ∧
        attainable (word s) (optimum (word s)) ∧
        (∀ k, attainable (word s) k → k ≤ optimum (word s)) ∧
        (69*optimum (word s)+199)/200 ≤ contacts (word s) f.pos

theorem of_certified (proof : Certified) : Guarantee := by
  obtain ⟨alg,⟨tm⟩,solves⟩ := proof
  refine ⟨fun s => binary (alg (word s)),⟨⟨tm.toTM0ComputableAux,tm.time,?_⟩⟩,?_⟩
  · intro s
    have h := tm.outputsFun (word s)
    rw [back] at h
    exact h
  intro s
  obtain ⟨f,dec,ok,win⟩ := solves (word s)
  refine ⟨?_,f,(read_binary s _).trans dec,ok,(greatest _).1,(greatest _).2,?_⟩
  · simpa [binary,word] using Binary.size dec
  obtain ⟨q,l,score⟩ := (greatest (word s)).1
  have h := win q l
  rw [score] at h
  exact (target_iff _ _).mpr h

end SquareFold.Bits
