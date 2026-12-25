module

public import CubicHP.StackOps

/-! Serialize a binary result in the order needed by the packed simulator. -/
@[expose] public section
namespace CubicHP.Machine.Stack

def send (i j : Port) := drain i (.put j)

theorem data_work (x w f a : Tape) :
    Run (send .data .work) (pack x w f a) (pack [] (x.reverse ++ w) f a)
      (2*x.length+2) := by
  induction x generalizing w with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (b::w)
    rw [List.length_cons,show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_data]
    exact put_work _ _ _ _ _

theorem work_aux (x w f a : Tape) :
    Run (send .work .aux) (pack x w f a) (pack x [] f (w.reverse ++ a))
      (2*w.length+2) := by
  induction w generalizing a with
  | nil => exact stop rfl
  | cons b w ih =>
    have h := ih (b::a)
    rw [List.length_cons,show 2*(w.length+1)+2 = 1+(2*w.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_work]
    exact put_aux _ _ _ _ _

theorem aux_data (x w f a : Tape) :
    Run (send .aux .data) (pack x w f a) (pack (a.reverse ++ x) w f [])
      (2*a.length+2) := by
  induction a generalizing x with
  | nil => exact stop rfl
  | cons b a ih =>
    have h := ih (b::x)
    rw [List.length_cons,show 2*(a.length+1)+2 = 1+(2*a.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_aux]
    exact put_data _ _ _ _ _

theorem work_data (x w f a : Tape) :
    Run (send .work .data) (pack x w f a) (pack (w.reverse ++ x) [] f a)
      (2*w.length+2) := by
  induction w generalizing x with
  | nil => exact stop rfl
  | cons b w ih =>
    have h := ih (b::x)
    rw [List.length_cons,show 2*(w.length+1)+2 = 1+(2*w.length+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_work]
    exact put_data _ _ _ _ _

def finish : Code :=
  send .data .work ;;ₛ send .work .aux ;;ₛ send .aux .data ;;ₛ .put .data true ;;ₛ .put .data true

theorem finish_run (x : Tape) : Run finish (plain x) (output x) (6*x.length+12) := by
  have h := (data_work x [] [] []).seq ((work_aux [] (x.reverse ++ []) [] []).seq
    ((aux_data [] [] [] ((x.reverse ++ []).reverse ++ [])).seq
      ((put_data _ _ _ _ true).seq (put_data _ _ _ _ true))))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  rw [show 6*x.length+12 = 2*x.length+2+(2*x.length+2+(2*x.length+2+(1+1+1)+1)+1)+1 by omega]
  simpa only [output,plain,finish,Bridge.stackOut,Bridge.padded,Trim.tag,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] using h

end CubicHP.Machine.Stack
