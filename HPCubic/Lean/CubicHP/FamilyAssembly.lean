module

public import CubicHP.SingleFamily

/-! Separate drawing problems. A double gets only the two ordered
lists from the timestamp proof. Its height is unbounded. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm LocalPlan Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Double

abbrev Painter := Bool → Bool → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Line

def Fast (f : Painter) :=
  ∀ {U : Type} {x : U → Bits} {d m : U → Bool} {l h j : U → ℕ} {a b : U → ℕ → ℕ},
    Test x (fun v => d v) → Test x (fun v => m v) → Num x l → Num x h →
    Access x a → Access x b → Num x j →
    Location x (fun v => f (d v) (m v) (l v) (h v) (a v) (b v) (j v))

def Works (f : Painter) :=
  ∀ (d m : Bool) {l h : ℕ} {H : ℕ → Prop} {a b : ℕ → ℕ}, 4 ≤ h →
    Samples H l (h+2) (h+4) a b →
    Template d m true l H (3*h) (f d m l h a b)

def Solved := ∃ f, Fast f ∧ Works f

def use (f : Painter) (c : Timing) (ys : Tags) (i h : ℕ) : Line :=
  f (down c.count i) (moved c.count c.tags ys i) (c.gap i) h
    (c.earlyTime i) (c.lateTime i (h+4))

theorem timed {f : Painter} (p : Fast f) {U : Type} {x : U → Bits}
    {c : U → Timing} {ys : U → Tags} {i h j : U → ℕ}
    (q : Profile x c) (y : TagsTime x ys) (k : Num x i) (u : Num x h) (m : Num x j) :
    Location x (fun v => use f (c v) (ys v) (i v) (h v) (j v)) :=
  p (a := fun v => (c v).earlyTime (i v))
    (b := fun v => (c v).lateTime (i v) (h v+4)) (q.down k) (q.moved y k)
    (q.gap k) u (q.early k) (q.late k (u.add (Num.lit _ 4))) m

end Double

namespace LocalPlan.Timing

def paint (f : Single.Table) (g : Double.Painter) (c : Timing) (ys : Tags)
    (i : ℕ) : Line :=
  let tag := c.kept ys i
  if tag.two then Double.use g c ys i (c.height i (tag.code/5))
  else Single.use f c i tag.credit

variable {f : Single.Table} {g : Double.Painter}

theorem paint_time (p : ∀ s, Single.Fast (f s)) (b : Double.Fast g)
    {c : Word → Timing} {ys : Word → Tags} (t : Profile letters c) (y : TagsTime letters ys) :
    DrawTime (fun w => paint f g (c w) (ys w)) := by
  intro U x w i j src k m
  have q := t.via w src
  have u := y.via w src
  have r := q.kept u k
  have h := q.height k (r.code.div (Num.lit _ 5))
  apply (r.two.loc (Double.timed b q u k h m) (Single.timed p q k r.credit m)).congr
  intro v
  simp only [paint]
  split <;> rfl

theorem paint_fits (p : ∀ s, Single.Works s (f s)) (b : Double.Works g)
    {c : Timing} {z : ℕ} (t : c.Good z) (ys : Tags) : c.Fits ys (paint f g c ys) := by
  intro i u _ r
  unfold paint payment
  generalize e : c.kept ys i = tag at r ⊢
  cases r with
  | @single k a l _ v w =>
    rw [Single.unmoved e]
    exact Single.correct p t u a l v w
  | @double h cheap _ m v =>
    have eq : (Tag.double h cheap).code / 5 = h := by cases cheap <;> simp [Tag.code] <;> omega
    simp only [Tag.two,ite_true,eq]
    exact b _ _ m v

end LocalPlan.Timing

theorem family_templates (singles : ∀ s, Single.Solved s) (doubles : Double.Solved) :
    Templates := by
  choose f a b using singles
  obtain ⟨g,t,u⟩ := doubles
  refine ⟨fun w => Timing.paint f g (frontTimes w) (back w),
    fun w => Timing.paint f g (backTimes w) (front w),
    Timing.paint_time a t (c := frontTimes) (ys := back) frontProfile backProfile.tags,
    Timing.paint_time a t (c := backTimes) (ys := front) backProfile frontProfile.tags,?_⟩
  exact fun _ h => ⟨Timing.paint_fits b u (front_good h) _,Timing.paint_fits b u (back_good h) _⟩

theorem families_suffice (singles : ∀ s, Single.Solved s) (doubles : Double.Solved)
    (circular : CircularWalk) : Target :=
  geometry_suffices (family_templates singles doubles) circular

end
end CubicHP.Ratio
