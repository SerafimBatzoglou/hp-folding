module

public import CubicHP.StackSplit

/-! Restore marked prefixes from reversed temporary stacks. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin

def emit (src dst : Port) :=
  drain src fun b => .put dst b ;;ₛ .put dst true

def duplicate :=
  drain .work fun b => .put .data b ;;ₛ .put .frame b ;;ₛ .put .frame true

theorem join_data (x z y f : Tape) :
    Run (emit .work .data) (pack (pairBits z y) x f [])
      (pack (pairBits (x.reverse ++ z) y) [] f []) (4*x.length+2) := by
  induction x generalizing z with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (b::z)
    rw [List.length_cons,show 4*(x.length+1)+2 = (1+1+1)+(4*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_work,pair_cons]
    exact (put_data _ _ _ _ b).seq (put_data _ _ _ _ true)

theorem join_frame (x z y w : Tape) :
    Run (emit .aux .frame) (pack [] w (pairBits z y) x)
      (pack [] w (pairBits (x.reverse ++ z) y) []) (4*x.length+2) := by
  induction x generalizing z with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (b::z)
    rw [List.length_cons,show 4*(x.length+1)+2 = (1+1+1)+(4*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_aux,pair_cons]
    exact (put_frame _ _ _ _ b).seq (put_frame _ _ _ _ true)

theorem dup_run (x z f : Tape) :
    Run duplicate (pack z x (pairBits z f) [])
      (pack (x.reverse ++ z) [] (pairBits (x.reverse ++ z) f) []) (6*x.length+2) := by
  induction x generalizing z with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (b::z)
    rw [List.length_cons,show 6*(x.length+1)+2 = (1+(1+1+1)+1)+(6*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_work,pair_cons]
    exact (put_data _ _ _ _ b).seq ((put_frame _ _ _ _ b).seq (put_frame _ _ _ _ true))

end CubicHP.Machine.Stack
