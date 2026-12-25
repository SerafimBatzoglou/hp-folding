module

public import FccHP.Model

/-! A signed arm represents an HHH type together with the choice of
face to be read as top. All indices wrap on the actual label cycle. -/
@[expose] public section
namespace FccHP

structure Tag (q : ℕ) where
  idx : Fin q
  plus : Bool
  deriving DecidableEq, Repr

namespace Tag
variable {q : ℕ} {a b : Tag q}

def up (i : Fin q) : Fin q :=
  if h : i.val+1 < q then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def down (i : Fin q) : Fin q :=
  if h : i.val = 0 then ⟨q-1,by omega⟩ else ⟨i.val-1,by omega⟩

theorem up_value (i : Fin q) :
    (up i).val = i.val+1 ∨ (up i).val + q = i.val+1 := by
  unfold up
  split
  · exact .inl rfl
  · right; change 0+q = i.val+1; omega

theorem down_value (i : Fin q) :
    (down i).val+1 = i.val ∨ (down i).val+1 = i.val+q := by
  unfold down
  split
  · right; change q-1+1 = i.val+q; omega
  · left; change i.val-1+1 = i.val; omega

@[simp] theorem up_down (i : Fin q) : up (down i) = i := by
  have := up_value (down i)
  have := down_value i
  apply Fin.ext
  omega

@[simp] theorem down_up (i : Fin q) : down (up i) = i := by
  have := down_value (up i)
  have := up_value i
  apply Fin.ext
  omega

theorem up_ne (size : 16 ≤ q) (i : Fin q) : up i ≠ i := by
  have := up_value i
  omega

theorem up_two (size : 16 ≤ q) (i : Fin q) : up (up i) ≠ i := by
  have := up_value i
  have := up_value (up i)
  omega

theorem up_four (size : 16 ≤ q) (i : Fin q) : up (up (up (up i))) ≠ i := by
  have := up_value i
  have := up_value (up i)
  have := up_value (up (up i))
  have := up_value (up (up (up i)))
  omega

def flip (a : Tag q) : Tag q := ⟨a.idx,!a.plus⟩
def label (a : Tag q) := if a.plus then a.idx else down a.idx
def next (a : Tag q) : Tag q := ⟨if a.plus then up a.idx else down a.idx,a.plus⟩
def target (a : Tag q) : Tag q := a.next.next.flip

@[simp] theorem flip_flip (a : Tag q) : a.flip.flip = a := by simp [flip]
@[simp] theorem back (a : Tag q) : a.next.flip.next = a.flip := by
  rcases a with ⟨i,s⟩
  cases s <;> simp [next,flip]

@[simp] theorem target_target (a : Tag q) : a.target.target = a := by simp [target]

theorem label_ne (size : 16 ≤ q) (a : Tag q) : a.label ≠ a.flip.label := by
  have ne : down a.idx ≠ a.idx := by
    intro h
    exact up_ne size _ ((congrArg up h.symm).trans (up_down _))
  cases h : a.plus <;> simp [label,flip,h,ne,Ne.symm ne]

theorem target_ne (size : 16 ≤ q) (a : Tag q) : a.label ≠ a.target.label := by
  rcases a with ⟨i,s⟩
  cases s
  · have h : down (down i) ≠ down i := by
      intro eq
      exact up_ne size (down i) ((congrArg up eq.symm).trans (up_down _))
    exact h.symm
  · simpa [target,next,flip,label] using (up_ne size i).symm

def Follows (a b : Tag q) := a.label = b.flip.label

theorem follows_iff : a.Follows b ↔ b = a.next ∨ b = a.flip := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t <;> simp [Follows,label,next,flip,eq_comm]
  all_goals first
    | exact ⟨fun h => by simpa only [up_down] using congrArg up h,fun h => congrArg down h⟩
    | exact ⟨fun h => by rw [h,up_down],fun h => by rw [h,down_up]⟩

theorem labels_unique (size : 16 ≤ q) (top : a.label = b.label)
    (bot : a.flip.label = b.flip.label) : a = b := by
  have h : a.flip.Follows b := bot
  rcases follows_iff.mp h with eq|eq
  · subst b
    rcases a with ⟨i,s⟩
    cases s <;> simp [label,flip,next] at top
    · exact (up_two size i (by rw [← top,up_down])).elim
    · exact (up_two size i (by rw [top,up_down,up_down]; exact top)).elim
  · rw [eq,flip_flip]

end Tag
end FccHP
