module

public import SquareHP.FullRows

/-! Exterior geometry, in integer coordinates independent of the
    length of the word. The span is from a to b. -/
@[expose] public section
namespace SquareHP.Draw

def arch (a b R i : ℤ) (p : Site) :=
  let r := R+20-i
  (((horiz b (b+r) i p ∨ vert (b+r) i (20+r) p) ∨
    horiz (a-r) (b+r) (20+r) p) ∨ vert (a-r) (i+2) (20+r) p) ∨
      horiz (a-r) a (i+2) p

def turnBack (b R : ℤ) (p : Site) :=
  (horiz b (b+R) 20 p ∨ vert (b+R) 19 20 p) ∨ horiz b (b+R) 19 p

def trail (a n i : ℤ) := horiz (a-n) a i

variable {a b R i : ℤ}

theorem arch_run (span : a < b) (big : 2 ≤ R) (u : i ≤ 18) :
    Run (b,i) (a,i+2) ((b-a + 6*(R+20-i) + 40-2*i-2).toNat+1) (arch a b R i) := by
  let r := R+20-i
  have v : 2 < r := by unfold r; omega
  have h := Run.eastward i (show b ≤ b+r by omega)
  have k := Run.upward (b+r) (show i ≤ 20+r by omega)
  have m := (Run.eastward (20+r) (show a-r ≤ b+r by omega)).reverse
  have n := (Run.upward (a-r) (show i+2 ≤ 20+r by omega)).reverse
  have l := Run.eastward (i+2) (show a-r ≤ a by omega)
  have q := h.connect k (fun _ x y => Prod.ext y.1 x.1)
  have t := q.connect m (by
    intro p x y
    refine Prod.ext ?_ y.1
    unfold horiz vert at *
    omega)
  have d := t.connect n (by
    intro p x y
    refine Prod.ext y.1 ?_
    unfold horiz vert at *
    omega)
  have w := d.connect l (by
    intro p x y
    refine Prod.ext ?_ y.1
    unfold horiz vert at *
    omega)
  convert w using 1
  · unfold r
    omega
  rfl

theorem turn_run (b : ℤ) (big : 2 ≤ R) :
    Run (b,20) (b,19) ((2*R+1).toNat+1) (turnBack b R) := by
  have h := Run.eastward 20 (show b ≤ b+R by omega)
  have k := (Run.upward (b+R) (by decide : (19:ℤ) ≤ 20)).reverse
  have l := (Run.eastward 19 (show b ≤ b+R by omega)).reverse
  have q := h.connect k (fun _ x y => Prod.ext y.1 x.1)
  have d := q.connect l (by
    intro p x y
    refine Prod.ext ?_ y.1
    unfold horiz vert at *
    omega)
  convert d using 1
  · omega
  rfl

end SquareHP.Draw
