module

public import CubicHP.CutZones

/-! Within one parity, the turn goes from marker n-1 to marker n.
The two tracks have separate clocks, each starting at local time zero. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
noncomputable section
open Weave

abbrev Tracks := Bool → Bool → Line

namespace Scene

def base (c : Scene) (b : Bool) := if b then c.n else 0
def startAt (c : Scene) (w : Word) (o b : Bool) := c.mark w o (c.base b)
def endAt (c : Scene) (w : Word) (o b : Bool) := c.mark w o (c.base b + c.n - 1)
def duration (c : Scene) (w : Word) (o b : Bool) := c.endAt w o b - c.startAt w o b
def quota (c : Scene) (o b : Bool) := ∑ i ∈ c.strip o (c.base b), c.s.bonus (c.pin o i)

structure Fits (c : Scene) (w : Word) (T : Tracks) : Prop where
  run : ∀ o b, Weave.Run (T o b) (c.duration w o b)
  zone : ∀ o b i, i ≤ c.duration w o b → Zone c.n o b (T o b i)
  pins : ∀ o b i, c.base b ≤ i → i < c.base b + c.n →
    T o b (c.mark w o i - c.startAt w o b) = center (2*c.n) o i
  bonus : ∀ o b, Wins (T o b) (c.duration w o b)
    (fun i => letter w (c.zero w) (c.startAt w o b + i)) (c.quota o b)

def railAt (c : Scene) (w : Word) (T : Tracks) (o b : Bool) : Line :=
  fun i => T o b (i - c.startAt w o b)

def arcLen (c : Scene) (w : Word) (o : Bool) :=
  c.startAt w o true - c.endAt w o false

def rowPath (c : Scene) (w : Word) (T : Tracks) (o : Bool) : Line :=
  splice (c.railAt w T o false) (turn (2*c.n) o (c.arcLen w o))
    (c.railAt w T o true) (c.endAt w o false) (c.startAt w o true)

variable {c : Scene} {w : Word} {T : Tracks} {i : ℕ}

@[simp] theorem start_lo (c : Scene) (w : Word) (o : Bool) :
    c.startAt w o false = c.mark w o 0 := rfl

@[simp] theorem start_hi (c : Scene) (w : Word) (o : Bool) :
    c.startAt w o true = c.mark w o c.n := rfl

@[simp] theorem end_lo (c : Scene) (w : Word) (o : Bool) :
    c.endAt w o false = c.mark w o (c.n-1) := by simp [endAt,base]

@[simp] theorem end_hi (c : Scene) (w : Word) (o : Bool) :
    c.endAt w o true = c.finish w o := by simp [endAt,base,finish,two_mul]

namespace OK
variable (g : c.OK w)
include g

theorem mark_le (o : Bool) {j : ℕ} (l : i ≤ j) (h : j < 2*c.n) :
    c.mark w o i ≤ c.mark w o j := by
  rcases l.eq_or_lt with rfl|u
  · exact le_rfl
  exact (g.mark_lt o u h).le

theorem bounds (o b : Bool) : c.startAt w o b ≤ c.endAt w o b := by
  have := g.pos
  apply g.mark_le <;> cases b <;> simp [base] <;> omega

theorem window (o b : Bool) (l : c.base b ≤ i) (h : i < c.base b + c.n) :
    c.startAt w o b ≤ c.mark w o i ∧ c.mark w o i ≤ c.endAt w o b := by
  have m : c.base b + c.n ≤ 2*c.n := by cases b <;> simp [base] <;> omega
  exact ⟨g.mark_le o l (by omega),g.mark_le o (by omega) (by omega)⟩

theorem arc_gap (o : Bool) : c.endAt w o false < c.startAt w o true := by
  have := g.turn_space o
  rw [end_lo,start_hi]
  omega

theorem arc_length (o : Bool) : 8 ≤ c.arcLen w o ∧ c.arcLen w o % 2 = 0 := by
  have := g.pos
  have := g.turn_space o
  have := g.even o (show c.n-1 < 2*c.n by omega)
  have := g.even o (show c.n < 2*c.n by omega)
  rw [arcLen,end_lo,start_hi]
  omega

theorem row_at (o b : Bool) (h : c.startAt w o b ≤ i) (v : i ≤ c.endAt w o b) :
    c.rowPath w T o i = c.railAt w T o b i := by
  cases b
  · exact splice_left v
  exact splice_right (g.arc_gap o) h

end OK

namespace Fits
variable (d : c.Fits w T) (g : c.OK w)
include d g

theorem half (o b : Bool) :
    Piece (c.railAt w T o b) (c.startAt w o b) (c.endAt w o b) (Zone c.n o b) :=
  Piece.shift (g.bounds o b) (d.run o b) (d.zone o b)

theorem arc (o : Bool) :
    Bridge (turn (2*c.n) o (c.arcLen w o)) (c.endAt w o false) (c.startAt w o true)
      (c.railAt w T o false (c.endAt w o false)) (c.railAt w T o true (c.startAt w o true))
      (Bend (2*c.n) o) := by
  have := g.pos
  obtain ⟨m,h⟩ := g.arc_length o
  have t : top (2*c.n) = c.n-1 := by unfold top; omega
  refine ⟨g.arc_gap o,turn_run _ _ m h,?_,?_,fun _ l v => turn_mem _ _ m h l v⟩
  · rw [turn_first,t,railAt,end_lo]
    exact (d.pins o false _ (by simp [base]) (by simp [base]; omega)).symm
  change turn _ _ (c.arcLen w o) (c.arcLen w o) = _
  rw [turn_last o (by omega) (by omega) m h,t,show c.n-1+1 = c.n by omega,railAt,start_hi]
  exact (d.pins o true _ le_rfl (by simp [base]; omega)).symm

theorem bank (o : Bool) :
    Piece (c.rowPath w T o) (c.mark w o 0) (c.finish w o) (Bank c.n o) := by
  rw [← start_lo,← end_hi]
  exact (d.half g o false).join (d.half g o true) (d.arc g o)
    (fun _ l r => l.clear r.1) (fun _ l r => Bool.false_ne_true (l.unique r).2)
    (fun _ l r => r.clear l.1)

theorem row_pin (o : Bool) (l : i < 2*c.n) :
    c.rowPath w T o (c.mark w o i) = center (2*c.n) o i := by
  have e (b : Bool) (a : c.base b ≤ i) (v : i < c.base b + c.n) :
      c.rowPath w T o (c.mark w o i) = center (2*c.n) o i := by
    obtain ⟨p,q⟩ := g.window o b a v
    rw [g.row_at o b p q]
    exact d.pins o b i a v
  by_cases h : i < c.n
  · exact e false (Nat.zero_le _) (by simp [base,h])
  exact e true (by simp [base]; omega) (by simp [base]; omega)

end Fits
end Scene
end
end CubicHP.Ratio.Slide
