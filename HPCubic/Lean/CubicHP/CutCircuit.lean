module

public import CubicHP.CutTracks

/-! Connect the two parity rows in increasing time. The last connector
uses the remaining time up to the padded period and returns to time zero. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Scene
noncomputable section
open Circle Weave

def joined (c : Scene) (w : Word) (T : Tracks) : Line :=
  splice (c.rowPath w T false) (connector false (c.mark w true 0 - c.finish w false))
    (c.rowPath w T true) (c.finish w false) (c.mark w true 0)

def path (c : Scene) (w : Word) (T : Tracks) : Line :=
  close (c.joined w T) (connector true (period w - c.finish w true)) (c.finish w true)

variable {c : Scene} {w : Word} {T : Tracks} {i : ℕ}

namespace OK
variable (g : c.OK w)
include g

theorem joined_at (o : Bool) (a : c.mark w o 0 ≤ i) (b : i ≤ c.finish w o) :
    c.joined w T i = c.rowPath w T o i := by
  cases o
  · exact splice_left b
  exact splice_right g.separated a

theorem path_at (o : Bool) (a : c.mark w o 0 ≤ i) (b : i ≤ c.finish w o) :
    c.path w T i = c.rowPath w T o i := by
  have := g.across g.last_lt g.last_lt
  have e : i ≤ c.finish w true := by cases o <;> unfold finish at * <;> omega
  rw [path,close_left e,g.joined_at o a b]

theorem track_at (o b : Bool) (l : i ≤ c.duration w o b) :
    c.path w T (c.startAt w o b + i) = T o b i := by
  have := g.pos
  have := g.bounds o b
  have a : c.mark w o 0 ≤ c.startAt w o b :=
    g.first_le o (by cases b <;> simp [base] <;> omega)
  have z : c.endAt w o b ≤ c.finish w o :=
    g.marked_le o (by cases b <;> simp [base] <;> omega)
  unfold duration at l
  rw [g.path_at o (by omega) (by omega),g.row_at o b (by omega) (by omega),railAt,
    Nat.add_sub_cancel_left]

end OK

namespace Fits
variable (d : c.Fits w T) (g : c.OK w)
include d g

theorem pins_all : c.Pinned w (c.path w T) := by
  intro o i l
  rw [g.path_at o (g.first_le o l) (g.marked_le o l),d.row_pin g o l]

theorem down :
    Bridge (connector false (c.mark w true 0 - c.finish w false))
      (c.finish w false) (c.mark w true 0)
      (c.rowPath w T false (c.finish w false)) (c.rowPath w T true (c.mark w true 0))
      (Foot false) := by
  have h := g.odd_gaps.1
  have := g.pos
  refine ⟨g.separated,connector_run _ h,?_,?_,fun _ l v => connector_mem _ l v⟩
  · rw [finish,d.row_pin g false g.last_lt,connector_first false (by omega : 2 ≤ 2*c.n)]
  rw [d.row_pin g true g.initial_lt,connector_last false (2*c.n) h]
  rfl

theorem openPath :
    Piece (c.joined w T) 0 (c.finish w true)
      (fun p => Bank c.n false p ∨ Foot false p ∨ Bank c.n true p) := by
  have m := (d.bank g false).join (d.bank g true) (d.down g)
    (fun _ l r => l.avoid false r) Bank.disjoint (fun _ l r => r.avoid false l)
  rw [initial] at m
  exact m

theorem back :
    Bridge (connector true (period w - c.finish w true))
      (c.finish w true) (period w)
      (c.joined w T (c.finish w true)) (c.joined w T 0) (Foot true) := by
  have h := g.odd_gaps.2
  have := g.pos
  refine ⟨g.small _ g.last_lt,connector_run _ h,?_,?_,fun _ l v => connector_mem _ l v⟩
  · rw [g.joined_at (i := c.finish w true) true (g.first_le _ g.last_lt) le_rfl,finish,d.row_pin g true g.last_lt,
      connector_first true (by omega : 2 ≤ 2*c.n)]
  have e := d.row_pin g false g.initial_lt
  rw [initial] at e
  rw [g.joined_at false (by simp) (Nat.zero_le _),e,connector_last true (2*c.n) h]
  rfl

theorem circuit : Circuit (c.path w T) (period w) := by
  apply (d.openPath g).seal (d.back g)
  rintro p (v|v|v) h
  · exact v.avoid true h
  · exact Foot.disjoint p v h
  exact v.avoid true h

end Fits
end
end CubicHP.Ratio.Slide.Scene
