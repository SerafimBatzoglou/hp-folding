module
public import TriAPX.PatchRows

/-! Locate all H sites of a forward or reversed insertion. Each
patch uses two such intervals with an exclusive eight-label range. -/
@[expose] public section
namespace TriAPX
namespace Triples.Insert
variable {α β : Type} [Fintype α] {B : Triples α} {D : Triples β} (I : D.Insert B)

def segment : Segment := ⟨I.lo.val,I.hi.val⟩

theorem encloses (a : β) :
    I.segment.lo ≤ B.firstH (I.key a) ∧ B.lastH (I.key a) ≤ I.segment.hi := by
  have t := I.place a
  have := D.stop a
  unfold segment lo hi Triples.lastH Triples.firstH
  rw [I.tag]
  simp only
  split at t <;> omega

omit [Fintype α] in
theorem earlier (fw : I.rev = false) {a b : β} (h : D.pos a < D.pos b) :
    B.firstH (I.key a) < B.firstH (I.key b) := by
  have x := I.place a
  have y := I.place b
  simp only [fw,Bool.false_eq_true,ite_false] at x y
  unfold Triples.firstH
  omega

end Triples.Insert

namespace Patch
variable {α : Type} [Fintype α] {B : Triples α} {k : ℕ} {d : Fin 3}

structure Bank (B : Triples α) (k : ℕ) (d : Fin 3) where
  early : (text d k).Insert B
  late : (text d k).Insert B
  first : early.rev = false
  second : late.rev = true
  before : early.hi.val < late.lo.val
  only : ∀ a, base d < B.tag a → B.tag a ≤ base d+8 →
    ∃ i, a = early.key i ∨ a = late.key i

namespace Bank
variable (A : Bank B k d)

def run : B.Run k where
  key := A.early.key
  base := base d
  increase _ _ h := A.early.earlier A.first ((line d).text_order k h)
  tags i := A.early.tag i

def pair : GuardPair B.word k :=
  A.run.pair A.late.key A.early.segment A.late.segment
    (by
      intro i a e
      rw [A.run.tags] at e
      change base d+i.val%8+1 = _ at e
      exact A.only a (by omega) (by omega))
    A.early.encloses A.late.encloses A.before

end Bank
end Patch
end TriAPX
