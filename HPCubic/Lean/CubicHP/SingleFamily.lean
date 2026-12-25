module

public import CubicHP.SingleMirror

/-! Each single family only needs to draw the ascending case. All
selection and reflection logic is shared by the seven alternatives. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Arm LocalPlan Weave Cost CubicHP.Machine.Stack
noncomputable section

abbrev Painter := Timing → ℕ → ℕ → Line

def Fast (f : Painter) :=
  ∀ {U : Type} {x : U → Bits} {c : U → Timing} {i h j : U → ℕ},
    Profile x c → Num x i → Num x h → Num x j →
    Location x (fun v => f (c v) (i v) (h v) (j v))

def Works (s : Single) (f : Painter) :=
  ∀ {c : Timing} {z i h : ℕ}, c.Good z → i+1 < c.count →
    c.site (i+1) < c.limit → c.clock (i+1) = c.time (c.site (i+1)) →
    s.price h ≤ 62 → s.Fits c i h →
    Template false false false (c.gap i) (c.observed i) (s.price h) (f c i h)

def Solved (s : Single) := ∃ f, Fast f ∧ Works s f

def both (f : Painter) : Artist := fun c i h d j => mirror d (f c i h j)

theorem Fast.both {f : Painter} (p : Fast f) : Timed (Single.both f) := by
  intro U x c i h j b q k u t m
  exact (p q k u m).mirror t

abbrev Table := Single → Painter

def use (t : Table) (c : Timing) (i r : ℕ) : Line :=
  draw (fun s => both (t s)) menu c i r (down c.count i)

theorem timed {f : Table} (p : ∀ s, Fast (f s))
    {U : Type} {x : U → Bits} {c : U → Timing} {i r j : U → ℕ}
    (q : Profile x c) (k : Num x i) (u : Num x r) (m : Num x j) :
    Location x (fun v => use f (c v) (i v) (r v) (j v)) :=
  timed_draw (f := fun s => both (f s)) (fun s => Fast.both (p s))
    menu q k u (q.down k) m

theorem correct {f : Table} (p : ∀ s, Works s (f s))
    {c : Timing} {z i r : ℕ} (q : c.Good z) (k : i+1 < c.count)
    (a : c.Alternative i r) (l : r ≤ 62)
    (u : c.site (i+1) < c.limit) (e : c.clock (i+1) = c.time (c.site (i+1))) :
    Template (down c.count i) false false (c.gap i) (c.observed i) r (use f c i r) := by
  let s := choose c i r menu
  have v : s.Accept c i r := chosen a
  have paid := v.1
  have h := oriented (p s q k u e (paid.le.trans l) v.2) (down c.count i)
  rw [paid] at h
  exact h

theorem unmoved {c : Timing} {ys : Tags} {i r : ℕ} (e : c.kept ys i = .single r) :
    moved c.count c.tags ys i = false := by
  have a : (Shift.keep c.count c.tags ys i).active := by
    change (c.kept ys i).active
    rw [e]; rfl
  have h : Arm.read c.tags i = .single r := (Shift.alive a).2.2.symm.trans e
  simp [moved,Shift.Move,h,Tag.spare]

end
end CubicHP.Ratio.Single
