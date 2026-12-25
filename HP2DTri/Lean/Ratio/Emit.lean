module
public import Ratio.ZigSteps
public import Ratio.StateTime

/-! Compile a move with any gap length. The coding function is a parameter
so the same result can also emit the bits for reverse traversal. -/
@[expose] public section
namespace Ratio.Cost
open Machine.Stack

variable {U V : Type} {x : U → Bits} {y : V → Bits}
  {n : U → ℕ} {s t : U → List Site}

def Emit (x : U → Bits) (s : U → List Site) :=
  ∀ e : Site → Bits, Writes x (fun u => (s u).flatMap e)

namespace Emit

theorem fixed (x : U → Bits) (l : List Site) : Emit x (fun _ => l) :=
  fun e => Writes.fixed _ (l.flatMap e)

theorem via (h : Emit x s) (g : V → U) (src : Writes y (fun v => x (g v))) :
    Emit y (fun v => s (g v)) := fun e => (h e).via g src

theorem congr (h : Emit x s) (eq : ∀ u, s u = t u) : Emit x t := funext eq ▸ h

theorem append (a : Emit x s) (b : Emit x t) : Emit x (fun u => s u ++ t u) :=
  fun e => ((a e).append (b e)).congr fun _ => List.flatMap_append.symm

theorem push (a : Emit x s) (p : Site) : Emit x (fun u => p :: s u) :=
  (fixed x [p]).append a

theorem snoc (a : Emit x s) (p : Site) : Emit x (fun u => s u ++ [p]) :=
  a.append (fixed _ [p])

theorem repeated (k : Num x n) (d : Site) :
    Emit x (fun u => List.replicate (n u) d) := by
  intro e
  apply Fast.congr (k.collect (f := fun _ _ => e d) (by intros; exact Writes.fixed _ _))
  intro u
  dsimp only
  induction n u with
  | zero => rfl
  | succ m ih => rw [collect_step,List.replicate_succ',List.flatMap_append,ih]; simp

theorem split_zero (k : Num x n) (f : ℕ → List Site)
    (pos : Emit x (fun u => f (n u - 1 + 1))) : Emit x (fun u => f (n u)) := by
  intro e
  apply Fast.congr ((k.eq (.lit _ 0)).branch ((fixed x (f 0)) e) (pos e))
  intro u
  dsimp only
  split
  · next h => rw [h]
  · next h => rw [Nat.sub_add_cancel (by omega)]

theorem bridge (k : Num x n) (a b d : Site) : Emit x (fun u => delta (zig a b d (n u))) := by
  have j := k.div (.lit _ 2)
  have t : Emit x (fun u => delta (zig a b d (n u % 2))) := by
    intro e
    apply Fast.congr (((k.mod (.lit _ 2)).eq (.lit _ 0)).branch
      ((fixed x (delta (zig a b d 0))) e) ((fixed x (delta (zig a b d 1))) e))
    intro u
    dsimp only
    split
    · next h => rw [h]
    · next h => rw [show n u % 2 = 1 by omega]
  exact (((repeated j d).append t).append (repeated j (-d))).congr
    fun u => (zig_steps a b d (n u)).symm

theorem detour (k : Num x n) (a b d : Site) :
    Emit x (fun u => delta (route a b d (n u))) := by
  apply split_zero k (fun i => delta (route a b d i))
  have j := k.sub (Num.lit _ 1)
  by_cases h : a+d = b
  · exact ((bridge j (corner b d) b d).push (corner b d - a)).congr
      fun u => by rw [route_steps,ite_eq_left h]
  by_cases g : b+d = a
  · exact ((bridge j a (corner a d) d).snoc (b - corner a d)).congr
      fun u => by rw [route_steps,ite_eq_right h,ite_eq_left g]
  exact (bridge j.succ a b d).congr fun u => by rw [route_steps,ite_eq_right h,ite_eq_right g]

theorem move (k : Num x n) (m : Move) : Emit x (fun u => m.steps (n u)) := by
  apply split_zero k m.steps
  have j := k.sub (Num.lit _ 1)
  apply split_zero j (fun i => m.steps (i+1))
  exact (((detour (j.sub (Num.lit _ 1)) m.a m.b m.d).snoc (m.q - m.b)).push m.a).congr
    fun _ => (m.long_steps _).symm

end Emit
end Ratio.Cost
