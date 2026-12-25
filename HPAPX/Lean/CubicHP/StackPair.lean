module

public import CubicHP.StackFork

/-! Projections, concatenation and constant functions on binary strings. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def clear (k : Port) := drain k fun _ => .skip

theorem clear_data (x w f : Tape) :
    Run (clear .data) (pack x w f []) (pack [] w f []) (2*x.length+2) := by
  induction x with
  | nil => exact stop rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    refine more (b := b) rfl ?_ ih
    rw [pop_data]
    exact .skip _

theorem clear_work (x w f : Tape) :
    Run (clear .work) (pack x w f []) (pack x [] f []) (2*w.length+2) := by
  induction w with
  | nil => exact stop rfl
  | cons b w ih =>
    rw [List.length_cons,show 2*(w.length+1)+2 = 1+(2*w.length+2)+1 by omega]
    refine more (b := b) rfl ?_ ih
    rw [pop_work]
    exact .skip _

def left := split .data ;;ₛ clear .data ;;ₛ send .work .data
def right := split .data ;;ₛ clear .work
def cat := split .data ;;ₛ send .work .data

theorem left_run (x y : Tape) :
    Acts left (pairBits x y) x (5*x.length+2*y.length+8) := by
  intro f
  have a := split_data x y [] f []
  have c := work_data [] x.reverse f []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a c
  exact ⟨_,by omega,a.seq ((clear_data _ _ _).seq c)⟩

theorem right_run (x y : Tape) :
    Acts right (pairBits x y) y (5*x.length+5) := by
  intro f
  have a := split_data x y [] f []
  have b := clear_work y x.reverse f
  simp only [List.append_nil,List.length_reverse] at a b
  exact ⟨_,by omega,a.seq b⟩

theorem cat_run (x y : Tape) :
    Acts cat (pairBits x y) (x ++ y) (5*x.length+5) := by
  intro f
  have a := split_data x y [] f []
  have b := work_data y x.reverse f []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  exact ⟨_,by omega,a.seq b⟩

namespace Fast
variable {U R : Type} {k : U → R} {x y z : U → Tape}

theorem linear (p : Code) (c d : ℕ)
    (h : ∀ u, Acts p (x u) (y u) (c*(x u).length+d)) : Fast k x y := by
  refine ⟨p,fun _ => ⟨C c * X + C d,fun u _ => ?_⟩⟩
  simpa only [eval_add,eval_mul,eval_C,eval_X] using h u

theorem fst (k : U → R) (x y : U → Tape) :
    Fast k (fun u => pairBits (x u) (y u)) x := by
  apply linear left 5 8
  intro u
  simp only [pairBits_length]
  exact (left_run _ _).weaken (by omega)

theorem snd (k : U → R) (x y : U → Tape) :
    Fast k (fun u => pairBits (x u) (y u)) y := by
  apply linear right 5 5
  intro u
  simp only [pairBits_length]
  exact (right_run _ _).weaken (by omega)

theorem append (a : Fast k x y) (b : Fast k x z) :
    Fast k x (fun u => y u ++ z u) := by
  apply (a.pair b).trans
  apply linear cat 5 5
  intro u
  simp only [pairBits_length]
  exact (cat_run _ _).weaken (by omega)

theorem const (k : U → R) (x : U → Tape) (v : Tape) :
    Fast k x (fun _ => v) := by
  apply linear (clear .data ;;ₛ prepend v) 2 (2*v.length+4)
  intro u f
  have w := clear_data (x u) [] f
  obtain ⟨_,t,b⟩ := prepend_run v [] f
  rw [List.append_nil] at b
  exact ⟨_,by omega,w.seq b⟩

end Fast

end CubicHP.Machine.Stack
