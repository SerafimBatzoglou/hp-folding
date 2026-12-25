module

public import CubicHP.TrackFragment

/-! Time inside a positive block has no wrap. Lifted calendar dates
and ordinary physical row dates give the same elapsed time, even
when a reverse row ends at tick equal to the entire period. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Circle Slide
noncomputable section

def tickAt (d : Job) (i : ℕ) := tick d.w d.o d.rev (d.mark i)
def chrono (d : Job) (i : ℕ) := d.c.mark d.w d.o (d.c.along d.o d.b i)
def startTime (d : Job) := d.c.startAt d.w d.o d.b
def stopTime (d : Job) := d.c.endAt d.w d.o d.b

private theorem elapsed_eq {P s e x y a b u v k : ℕ} {rev : Bool}
    (inc : u < v) (ord : a < b) (cap : b ≤ P)
    (cx : s ≤ x ∧ x ≤ e ∧ x < P ∧ u = if rev then e-x else x-s)
    (cy : s ≤ y ∧ y ≤ e ∧ y < P ∧ v = if rev then e-y else y-s)
    (rx : k+x = (if rev then P-a else a) ∨ k+x = (if rev then P-a else a)+P)
    (ry : k+y = (if rev then P-b else b) ∨ k+y = (if rev then P-b else b)+P) :
    v-u = b-a := by
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte] at cx cy rx ry <;> omega

namespace Live
variable {d : Job} {i j : ℕ} (h : d.Live)
include h

theorem add_width : d.a+d.width = d.z := by
  have := h.endpoints
  unfold width
  omega

theorem increasing (l : i < j) (u : j ≤ d.width) :
    d.tickAt (d.a+i) < d.tickAt (d.a+j) := by
  obtain ⟨k,c,e,endpt⟩ := h.locate
  obtain ⟨r,m⟩ := List.mem_iff_getElem?.mp h.first_in
  have x := (List.getElem?_eq_some_iff.mp m).choose
  have a := h.consecutive ((e r x).trans m) x endpt
  exact (tick_order h.use (a i (l.le.trans u)).2 (a j u).2).mpr (by omega)

theorem ordinary (l : i < d.n) : Good d.w d.o d.rev (d.mark i) :=
  good h.use.positive (h.use.in_row d.o d.b l)

theorem lift (l : i < d.n) :
    d.c.zero d.w + d.chrono i = orient d.w d.rev (d.tickAt i) ∨
    d.c.zero d.w + d.chrono i = orient d.w d.rev (d.tickAt i) + period d.w := by
  have e : d.c.raw (d.c.posAt d.o d.b i) = orient d.w d.rev (d.tickAt i) :=
    h.use.clock_eq d.o d.b l
  have g : d.c.OK d.w := chosen_ok h.use
  rw [← e,chrono,g.restore d.o (d.c.along_lt d.o d.b l)]
  unfold Scene.absolute Scene.stamp Scene.unwrapped
  split
  · left; exact Nat.add_zero _
  right; rfl

theorem clock (l : i < d.n) :
    d.startTime ≤ d.chrono i ∧ d.chrono i ≤ d.stopTime ∧ d.chrono i < period d.w ∧
    d.whole.time i = if d.rev then d.stopTime - d.chrono i else d.chrono i - d.startTime := by
  obtain ⟨a,b⟩ := d.c.along_in d.o d.b l
  obtain ⟨x,y⟩ := (chosen_ok h.use).window d.o d.b a b
  refine ⟨x,y,(chosen_ok h.use).small d.o (d.c.along_lt d.o d.b l),?_⟩
  change Scene.read d.rev (d.stopTime-d.startTime) (d.chrono i-d.startTime) = _
  change d.startTime ≤ d.chrono i at x
  change d.chrono i ≤ d.stopTime at y
  unfold Scene.read
  split <;> omega

theorem time (l : i ≤ d.width) :
    d.localBoard.time i = d.tickAt (d.a+i) - d.tickAt d.a := by
  change d.whole.time (d.a+i) - d.whole.time d.a = _
  by_cases v : i = 0
  · simp [v]
  have u : d.a+i < d.n := by have := h.add_width; have := h.endpoints; omega
  have m : d.a < d.n := by omega
  have x : d.whole.time d.a < d.whole.time (d.a+i) :=
    (chosen_ok h.use).elapsed_lt d.o d.b (show d.a < d.a+i by omega) u
  have y := h.increasing (Nat.pos_of_ne_zero v) l
  rw [Nat.add_zero] at y
  have a : d.tickAt (d.a+i) ≤ period d.w := (h.ordinary u).cap
  have c := h.clock m
  have e := h.clock u
  have r := h.lift m
  have s := h.lift u
  exact elapsed_eq (k := d.c.zero d.w) (rev := d.rev) x y a c e r s

theorem duration : d.tickAt d.a + d.localBoard.duration = d.tickAt d.z := by
  have v := h.add_width
  have t := h.time (le_refl d.width)
  have y := h.increasing (show 0 < d.width by have := h.endpoints; omega) le_rfl
  rw [Nat.add_zero] at y
  rw [v] at t y
  change d.tickAt d.a + d.localBoard.time d.width = _
  rw [t,Nat.add_sub_of_le y.le]

end Live
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
