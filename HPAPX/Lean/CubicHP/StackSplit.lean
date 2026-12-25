module

public import CubicHP.StackReduction

/-! Parse a self-delimiting binary prefix on either data or frame. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin

theorem pair_cons (b : Bool) (x y : Tape) :
    pairBits (b::x) y = true :: b :: pairBits x y := rfl

theorem pair_nil (y : Tape) : pairBits [] y = false :: y := rfl

def grab (k : Port) : Code :=
  .read k (fun _ => false) (fun b => .put .work (b.getD false))

def split (k : Port) : Code :=
  .read k (fun a => a.getD false) (fun a => if a.getD false then grab k else .skip)

theorem split_data (x y w d a : Tape) :
    Run (split .data) (pack (pairBits x y) w d a)
      (pack y (x.reverse ++ w) d a) (3*x.length+2) := by
  induction x generalizing w with
  | nil =>
    refine Run.exit (some false) rfl rfl ?_
    rw [pop_data]
    exact .skip _
  | cons b x ih =>
    have h := ih (b::w)
    rw [List.length_cons, show 3*(x.length+1)+2 = (1+1)+(3*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Run.repeat (some true) rfl rfl ?_ h
    rw [pop_data,pair_cons,List.tail_cons]
    refine Run.exit (some b) rfl rfl ?_
    rw [pop_data]
    exact put_work _ _ _ _ _

theorem split_frame (x y w d a : Tape) :
    Run (split .frame) (pack d w (pairBits x y) a)
      (pack d (x.reverse ++ w) y a) (3*x.length+2) := by
  induction x generalizing w with
  | nil =>
    refine Run.exit (some false) rfl rfl ?_
    rw [pop_frame]
    exact .skip _
  | cons b x ih =>
    have h := ih (b::w)
    rw [List.length_cons, show 3*(x.length+1)+2 = (1+1)+(3*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Run.repeat (some true) rfl rfl ?_ h
    rw [pop_frame,pair_cons,List.tail_cons]
    refine Run.exit (some b) rfl rfl ?_
    rw [pop_frame]
    exact put_work _ _ _ _ _

end CubicHP.Machine.Stack
