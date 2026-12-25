module
public import TriAPX.OrdinarySpan

/-! Turn the full eight-row order into a frame for the unrestricted
contact scan. No bound on k other than positivity is needed. -/
@[expose] public section
namespace TriAPX.Slots.Ordinary
open Family
variable {k : ℕ} {α : Type} [Fintype α] {B : Triples α} (U : Ordinary B k)

def run (d : Fin 4) : B.Run k where
  key := U.key d false
  base := U.base+8*d.val
  tags := U.label d false
  increase i j h := by
    have t : time d i false < time d j false := Nat.add_lt_add_left h _
    have q := U.separated t
    have r := (U.contained (time d i false)).2.1
    unfold beginH endH at q r
    rw [decode,decode] at q
    rw [decode] at r
    unfold key
    omega

theorem before : ∀ d, row d false < row d true := by decide +kernel

def guard (d : Fin 4) : GuardPair B.word k :=
  (U.run d).pair (U.key d true) (U.span (row d false)) (U.span (row d true))
    (U.only d) (U.inside d false) (U.inside d true) (U.ordered (before d))

theorem order : (U.guard 0).layout (U.guard 1) := by
  have g (i j : Fin 8) (h : i < j) := U.ordered h
  exact .inr ⟨g 1 4 (by decide),g 6 7 (by decide),U.guard 2,U.guard 3,
    ⟨g 0 1 (by decide),g 1 3 (by decide),g 3 7 (by decide)⟩,
    ⟨g 0 2 (by decide),g 2 3 (by decide),g 3 5 (by decide)⟩,
    ⟨g 2 4 (by decide),g 4 5 (by decide),g 5 6 (by decide)⟩⟩

def frame : Frame B.word k := ⟨U.guard 0,U.guard 1,U.order⟩

theorem capture {f : Fold B.word} (small : 22 * deficit f < k) :
    ∃ P : ContactPair f, U.frame.Captured P :=
  U.frame.capture B.spelling.isolated B.spelling.odd B.spelling.tailed small

end TriAPX.Slots.Ordinary
