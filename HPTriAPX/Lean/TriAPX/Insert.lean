module
public import TriAPX.SlidingScore

/-! An occurrence of one family of triples in another spelled word.
Coordinates are always measured in the original reading of the insert. -/
@[expose] public section
namespace TriAPX.Triples
variable {α β : Type}

structure Insert (D : Triples β) (B : Triples α) where
  start : ℕ
  rev : Bool
  key : β → α
  room : start + D.s ≤ B.s
  tag : ∀ a, B.tag (key a) = D.tag a
  place : ∀ a, (B.pos (key a) : ℤ) = (start : ℤ) +
    if rev then (D.s : ℤ) - ((D.pos a : ℤ) + 4*D.tag a + 6) else (D.pos a : ℤ)

def selfInsert (B : Triples α) : B.Insert B where
  start := 0
  rev := false
  key := id
  room := by simp
  tag _ := rfl
  place _ := by simp

namespace Insert
variable {D : Triples β} {B : Triples α} (H : D.Insert B) [Fintype α]

def lo : Idx B.word :=
  ⟨B.spelling.pad + H.start,by
    have t : B.spelling.s = B.s := rfl
    have := H.room
    rw [B.spelling.length,Spelling.width]
    omega⟩

def hi : Idx B.word :=
  ⟨B.spelling.pad + H.start + D.s,by
    have t : B.spelling.s = B.s := rfl
    have := H.room
    rw [B.spelling.length,Spelling.width]
    omega⟩

theorem width : (H.hi.val : ℤ) - H.lo.val = D.s := by simp [lo,hi]

def read (i : Idx B.word) : ℤ :=
  if H.rev then (H.hi.val : ℤ)-i.val else (i.val : ℤ)-H.lo.val

theorem limits {i : Idx B.word} (l : 0 ≤ H.read i) (u : H.read i ≤ D.s) :
    H.lo.val ≤ i.val ∧ i.val ≤ H.hi.val := by
  have := H.width
  unfold read at l u
  split_ifs at l u <;> omega

def mark (a : β) := B.mark (H.key a)

theorem marker (a : β) : H.mark a ∈ markers B.word := B.markers_iff.mpr ⟨_,rfl⟩

theorem size (a : β) : (block B.word (H.mark a)).card = 2*D.tag a+1 := by
  rw [mark,B.mark_size,H.tag]

theorem extent {a : β} {i : Idx B.word} (h : i ∈ block B.word (H.mark a)) :
    (D.pos a : ℤ)+3 ≤ H.read i ∧ H.read i ≤ (D.pos a : ℤ)+4*D.tag a+3 := by
  have t := B.spelling.extent (a := (H.key a,1)) h
  change B.spelling.pad + B.startAt (H.key a,1) ≤ i.val ∧
    i.val ≤ B.spelling.pad + B.startAt (H.key a,1)+4*B.label (H.key a,1) at t
  simp [startAt,label,H.tag] at t
  have m := H.place a
  unfold read hi lo
  simp only
  split_ifs at m ⊢ <;> omega

theorem mark_range (a : β) :
    (D.pos a : ℤ) ≤ H.read (H.mark a) ∧
    H.read (H.mark a) ≤ (D.pos a : ℤ)+4*D.tag a+6 := by
  have t := B.mark_val (H.key a)
  have m := H.place a
  unfold mark read hi lo
  simp only
  split_ifs at m ⊢ <;> omega

theorem span (a : β) : H.lo.val ≤ (H.mark a).val ∧ (H.mark a).val ≤ H.hi.val := by
  have := H.mark_range a
  have := D.stop a
  exact H.limits (by omega) (by omega)

end Insert
end TriAPX.Triples
