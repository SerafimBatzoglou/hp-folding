module

public import CubicHP.StackJoin

/-! Save, exchange and collect over an arbitrary older frame. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin

theorem data_aux (x w f a : Tape) :
    Run (send .data .aux) (pack x w f a) (pack [] w f (x.reverse ++ a))
      (2*x.length+2) := by
  induction x generalizing a with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (b::a)
    rw [List.length_cons,show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_data]
    exact put_aux _ _ _ _ _

def save := send .data .work ;;ₛ .put .frame false ;;ₛ duplicate

def exchange := split .frame ;;ₛ send .data .aux ;;ₛ .put .frame false ;;ₛ
    emit .aux .frame ;;ₛ send .work .data

def collect := split .frame ;;ₛ .put .data false ;;ₛ emit .work .data

theorem save_run (x f : Tape) :
    Run save (ready x f) (ready x (pairBits x f)) (8*x.length+7) := by
  have a := data_work x [] f []
  have b := dup_run x.reverse [] f
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  rw [show 8*x.length+7 = 2*x.length+2+(1+(6*x.length+2)+1)+1 by omega]
  exact a.seq ((put_frame _ _ _ _ false).seq b)

theorem exchange_run (x y f : Tape) :
    Run exchange (ready y (pairBits x f)) (ready x (pairBits y f))
      (5*x.length+6*y.length+13) := by
  have a := split_frame x f [] y []
  have b := data_aux y x.reverse f []
  have c := join_frame y.reverse [] f x.reverse
  have d := work_data [] x.reverse (pairBits y f) []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d
  rw [show 5*x.length+6*y.length+13 = 3*x.length+2+(2*y.length+2+
      (1+(4*y.length+2+(2*x.length+2)+1)+1)+1)+1 by omega]
  exact a.seq (b.seq ((put_frame _ _ _ _ false).seq (c.seq d)))

theorem collect_run (x y f : Tape) :
    Run collect (ready y (pairBits x f)) (ready (pairBits x y) f) (7*x.length+7) := by
  have a := split_frame x f [] y []
  have b := join_data x.reverse [] y f
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  rw [show 7*x.length+7 = 3*x.length+2+(1+(4*x.length+2)+1)+1 by omega]
  exact a.seq ((put_data _ _ _ _ false).seq b)

end CubicHP.Machine.Stack
