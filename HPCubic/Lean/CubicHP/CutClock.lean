module

public import CubicHP.CutInterior

/-! Time on the unwrapped cut. Increase wrapped times by the even
padded period. Strict order and parity then force the turn lengths. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
noncomputable section
open Circle

structure Scene extends Schedule where
  raw : ℕ → ℕ

namespace Scene

def unwrapped (c : Scene) (w : Word) (r : ℕ) :=
  c.raw (rotate c.s.size c.cut r) + if c.cut+r < c.s.size then 0 else period w

def stamp (c : Scene) (w : Word) (o : Bool) (a : ℕ) :=
  c.unwrapped w (c.select o a)

def absolute (c : Scene) (w : Word) (o : Bool) (a : ℕ) :=
  c.stamp w o (c.offset a)

def zero (c : Scene) (w : Word) := c.absolute w false 0

def mark (c : Scene) (w : Word) (o : Bool) (a : ℕ) :=
  c.absolute w o a - c.zero w

structure OK (c : Scene) (w : Word) : Prop extends c.toSchedule.OK where
  many : 5 ≤ c.len
  valid : ∀ i < c.s.size, c.raw i < w.length ∧ c.raw i % 2 = (c.s.color i).toNat ∧
    (c.s.dummy i = 0 → w[c.raw i]? = some Letter.H)
  earlier : ∀ {i j}, i < j → j < c.s.size → c.raw i < c.raw j

variable {c : Scene} {w : Word} {a b : ℕ}

namespace OK
variable (g : c.OK w)
include g

theorem pos : 0 < c.n := by
  have := g.many
  unfold Schedule.n width
  omega

theorem around (l : a < b) (h : b < c.s.size) :
    c.unwrapped w a < c.unwrapped w b ∧ c.unwrapped w b < c.unwrapped w a + period w := by
  have t := g.bound
  let i := rotate c.s.size c.cut a
  let j := rotate c.s.size c.cut b
  have x : i < c.s.size := rotate_bound t (l.trans h)
  have y : j < c.s.size := rotate_bound t h
  have u := (g.valid _ x).1
  have v := (g.valid _ y).1
  have z := period_long w
  have f := fun e : i < j => g.earlier e y
  have r := fun e : j < i => g.earlier e x
  unfold unwrapped
  change c.raw i + _ < c.raw j + _ ∧ c.raw j + _ < c.raw i + _ + _
  split_ifs <;> first
    | (have := f (by unfold i j rotate; split_ifs; omega); omega)
    | (have := r (by unfold i j rotate; split_ifs; omega); omega)

theorem unwrapped_bound (h : a < c.s.size) : c.unwrapped w a < 2*period w := by
  have := (g.valid _ (rotate_bound g.bound h)).1
  have := period_long w
  unfold unwrapped
  split <;> omega

theorem unwrapped_mod (h : a < c.s.size) :
    c.unwrapped w a % period w = c.raw (rotate c.s.size c.cut a) := by
  have := (g.valid _ (rotate_bound g.bound h)).1
  have := period_long w
  have l : c.raw (rotate c.s.size c.cut a) < period w := by omega
  unfold unwrapped
  split <;> simp [Nat.mod_eq_of_lt l]

theorem color (o : Bool) (h : a < c.len) : c.stamp w o a % 2 = o.toNat := by
  have x := g.toOK.choice o h
  have f := (g.valid _ (rotate_bound g.bound x.1)).2.1
  rw [show c.s.color (rotate c.s.size c.cut (c.select o a)) = o from x.2.1.1] at f
  have := period_even w
  unfold stamp unwrapped
  split <;> omega

theorem ordered (o : Bool) (l : a < b) (h : b < c.len) :
    c.stamp w o a < c.stamp w o b :=
  (g.around (g.toOK.selected_lt o l h) (g.toOK.choice o h).1).1

theorem spread (o : Bool) (l : a ≤ b) (h : b < c.len) :
    c.stamp w o a + 2*(b-a) ≤ c.stamp w o b := by
  induction b,l using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have f := g.ordered o (show b < b+1 by omega) h
    have x := g.color o h
    have y := g.color o (show b < c.len by omega)
    have := ih (by omega)
    omega

theorem abs_lt (o : Bool) (l : a < b) (h : b < 2*c.n) :
    c.absolute w o a < c.absolute w o b :=
  g.ordered o (c.offset_lt l) (Schedule.offset_bound h)

theorem abs_across (l : a < 2*c.n) (h : b < 2*c.n) :
    c.absolute w false a < c.absolute w true b ∧
      c.absolute w true b < c.absolute w false a + period w :=
  g.around (g.toOK.across (Schedule.offset_bound l) (Schedule.offset_bound h))
    (g.toOK.choice _ (Schedule.offset_bound h)).1

theorem start_le : c.zero w ≤ 2*period w :=
  (g.unwrapped_bound (g.toOK.choice false
    (Schedule.offset_bound (show 0 < 2*c.n from Nat.mul_pos (by decide) g.pos))).1).le

theorem within (o : Bool) (h : a < 2*c.n) :
    c.zero w ≤ c.absolute w o a ∧ c.absolute w o a < c.zero w + period w := by
  have l : 0 < 2*c.n := by omega
  cases o
  · unfold zero
    have x := g.abs_across h l
    have y := g.abs_across l l
    rcases Nat.eq_or_lt_of_le (Nat.zero_le a) with e|e
    · subst a; omega
    have := g.abs_lt false e h
    omega
  · exact ⟨(g.abs_across l h).1.le,(g.abs_across l h).2⟩

theorem restore (o : Bool) (h : a < 2*c.n) :
    c.zero w + c.mark w o a = c.absolute w o a :=
  Nat.add_sub_of_le (g.within o h).1

theorem small (o : Bool) (h : a < 2*c.n) : c.mark w o a < period w := by
  have := g.within o h
  unfold mark
  omega

theorem real (o : Bool) (h : a < 2*c.n) (r : c.s.dummy (c.pin o a) = 0) :
    Weave.letter w (c.zero w) (c.mark w o a) := by
  have e : (c.absolute w o a) % period w = c.raw (c.pin o a) :=
    g.unwrapped_mod (g.toOK.choice _ (Schedule.offset_bound h)).1
  rw [Weave.letter,g.restore o h,e]
  exact (g.valid _ (g.toOK.pin_lt o h)).2.2 r

theorem mark_lt (o : Bool) (l : a < b) (h : b < 2*c.n) :
    c.mark w o a < c.mark w o b := by
  have := g.abs_lt o l h
  have := g.restore o (l.trans h)
  have := g.restore o h
  omega

theorem across (l : a < 2*c.n) (h : b < 2*c.n) :
    c.mark w false a < c.mark w true b := by
  have := g.abs_across l h
  have := g.restore false l
  have := g.restore true h
  omega

theorem even (o : Bool) (h : a < 2*c.n) : c.mark w o a % 2 = o.toNat := by
  have e : c.absolute w o a % 2 = o.toNat := g.color _ (Schedule.offset_bound h)
  have := g.restore o h
  have y : c.zero w % 2 = 0 := g.color false (Schedule.offset_bound (show 0 < 2*c.n by omega))
  omega

theorem turn_space (o : Bool) : c.mark w o (c.n-1) + 8 ≤ c.mark w o c.n := by
  have t := g.pos
  have e := Schedule.gap t
  have p : c.absolute w o (c.n-1) + 2*(c.offset c.n-c.offset (c.n-1)) ≤ c.absolute w o c.n :=
    g.spread o (by omega) (Schedule.offset_bound (by omega))
  have := g.restore o (show c.n-1 < 2*c.n by omega)
  have := g.restore o (show c.n < 2*c.n by omega)
  omega

end OK

@[simp] theorem initial (c : Scene) (w : Word) : c.mark w false 0 = 0 :=
  Nat.sub_self _

end Scene
end
end CubicHP.Ratio.Slide
