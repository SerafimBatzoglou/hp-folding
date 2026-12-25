module

public import TriAPX.TranslateMoves

/-! Adapted from the pinned CubicHP.DecodeWalk for triangular steps.
Reject mismatched lengths and self-intersections. Every unrestricted fold survives translation with exactly its score. -/
@[expose] public section
namespace TriAPX.Binary

open CubicHP.BinarySource
variable {w : Word}

def decode (w : Word) (x : Candidate) : Option (Fold w) := do
  let ds ← parse x
  if _ : ds.length = w.length-1 then
    if a : ∀ i j, coords w ds i = coords w ds j → i = j then
      if b : ∀ i j : Idx w, i.val+1 = j.val → Adj (coords w ds i) (coords w ds j) then
        return ⟨coords w ds,fun _ _ => a _ _,b⟩
      else none
    else none
  else none

def canonical (f : Fold w) : Fold w where
  pos := coords w (moves f)
  avoid := unique f
  step i j h := (adj f i j).mpr (f.step i j h)

theorem recovers (f : Fold w) : decode w (encode f) = some (canonical f) := by
  have len : (moves f).length = w.length-1 := List.length_ofFn
  have inj : ∀ i j, coords w (moves f) i = coords w (moves f) j → i = j :=
    fun _ _ e => unique f e
  have unit : ∀ i j : Idx w, i.val+1 = j.val →
      Adj (coords w (moves f) i) (coords w (moves f) j) := (canonical f).step
  simp only [decode,parsed,Option.bind_eq_bind,Option.bind_some,len,↓reduceDIte]
  rw [dite_eq_left inj,dite_eq_left unit]
  rfl

theorem preserves (f : Fold w) : (canonical f).score = f.score := by
  have e : (canonical f).contacts = f.contacts := by
    ext ⟨i,j⟩
    simp only [Fold.mem_contacts,canonical,adj]
  exact congrArg Finset.card e

theorem feasible_size {x : Candidate} {f : Fold w} (h : decode w x = some f) :
    x.length = 3*(w.length-1) := by
  cases e : parse x with
  | none => simp [decode,e] at h
  | some ds =>
    have len : ds.length = w.length-1 := by
      by_contra c
      simp [decode,e,c] at h
    rw [length_parse e,len]

end TriAPX.Binary
