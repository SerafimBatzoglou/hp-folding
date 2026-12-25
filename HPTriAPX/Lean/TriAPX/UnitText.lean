module
public import TriAPX.PairOrder

/-! Place all paired triples of a complete unit on the time line used
by the literal-word constructor. -/
@[expose] public section
namespace TriAPX

theorem Triples.equal {α : Type} {B C : Triples α} (s : B.s = C.s)
    (p : ∀ i, B.pos i = C.pos i) (t : ∀ i, B.tag i = C.tag i) : B = C := by
  have q := funext p
  have u := funext t
  cases B; cases C
  simp only at s q u
  subst_vars
  rfl

namespace Slots.Outer
variable {k : ℕ} {T l r : ℤ} (A : Outer k T) (p : 0 ≤ l) (q : 0 ≤ r)

def tick (a : PairId k) := A.offset p (index a) (index a).isLt

theorem tick_bounds (a : PairId k) :
    0 < A.tick p a ∧ A.tick p a + Strip.steps (A.rack.markSize a.1) < (A.draw p q).len := by
  have h := A.draw_bounds p q (index a).isLt
  rw [(A.rack.index_data a).1] at h
  exact h

theorem tick_order {a b : PairId k} (h : index a < index b) :
    A.tick p a + Strip.steps (A.rack.markSize a.1) < A.tick p b := by
  have g := A.apart (index a).isLt (index b).isLt h
  rw [(A.rack.index_data a).1] at g
  unfold tick offset
  omega

def text : Triples (PairId k) where
  s := (A.draw p q).len.toNat
  pos a := (A.tick p a).toNat+1
  tag a := A.rack.markSize a.1
  positive a := A.rack.positive a.1
  stop a := by
    have h := A.tick_bounds p q a
    unfold Strip.steps at h
    omega
  apart a b ne := by
    have x := (A.tick_bounds p q a).1
    have y := (A.tick_bounds p q b).1
    rcases lt_or_gt_of_ne (show index a ≠ index b from fun h => ne (index_inj h)) with g|g
    · have t := A.tick_order p g
      unfold Strip.steps at t
      omega
    have t := A.tick_order p g
    unfold Strip.steps at t
    omega

theorem paired : (A.text p q).Paired := fun _ => rfl

theorem position (a : PairId k) : ((A.text p q).pos a : ℤ) = A.tick p a + 1 := by
  have := (A.tick_bounds p q a).1
  change ((↑((A.tick p a).toNat+1)) : ℤ) = _
  omega

theorem same_text (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.text p q = B.text p q := by
  apply Triples.equal
  · exact congrArg Int.toNat (A.same_length p q B same radius)
  · intro a
    have h : A.tick p a = B.tick p a := A.same_offset p B same radius _
    exact congrArg (fun z : ℤ => z.toNat+1) h
  intro a
  change A.rack.markSize a.1 = B.rack.markSize a.1
  rw [same]

def slideText := A.text (l := 2*A.S.K) (r := 2*A.S.K)
  (mul_nonneg (by decide) A.S.down.le) (mul_nonneg (by decide) A.S.down.le)

theorem slide_same (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.slideText = B.slideText := by
  unfold slideText
  rw [A.same_text _ _ B same radius]
  congr 1 <;> rw [A.scale,B.scale]

theorem slide_word (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.slideText.word = B.slideText.word := by rw [A.slide_same B same radius]

end Slots.Outer
end TriAPX
