module

public import CubicHP.StackSize

/-! Elementary changes to a stack and iteration until it is empty. -/
@[expose] public section
namespace CubicHP.Machine.Stack

section Changes
variable (x w f a : Tape) (b : Bool)

@[simp] theorem push_data :
    push (pack x w f a) .data b = pack (b::x) w f a := by
  funext k; cases k <;> rfl
@[simp] theorem pop_data :
    pop (pack x w f a) .data = pack x.tail w f a := by
  funext k; cases k <;> rfl
theorem put_data :
    Run (.put .data b) (pack x w f a) (pack (b::x) w f a) 1 := by
  rw [← push_data]; exact .put _ _ _

@[simp] theorem push_work :
    push (pack x w f a) .work b = pack x (b::w) f a := by
  funext k; cases k <;> rfl
@[simp] theorem pop_work :
    pop (pack x w f a) .work = pack x w.tail f a := by
  funext k; cases k <;> rfl
theorem put_work :
    Run (.put .work b) (pack x w f a) (pack x (b::w) f a) 1 := by
  rw [← push_work]; exact .put _ _ _

@[simp] theorem push_frame :
    push (pack x w f a) .frame b = pack x w (b::f) a := by
  funext k; cases k <;> rfl
@[simp] theorem pop_frame :
    pop (pack x w f a) .frame = pack x w f.tail a := by
  funext k; cases k <;> rfl
theorem put_frame :
    Run (.put .frame b) (pack x w f a) (pack x w (b::f) a) 1 := by
  rw [← push_frame]; exact .put _ _ _

@[simp] theorem push_aux :
    push (pack x w f a) .aux b = pack x w f (b::a) := by
  funext k; cases k <;> rfl
@[simp] theorem pop_aux :
    pop (pack x w f a) .aux = pack x w f a.tail := by
  funext k; cases k <;> rfl
theorem put_aux :
    Run (.put .aux b) (pack x w f a) (pack x w f (b::a)) 1 := by
  rw [← push_aux]; exact .put _ _ _
end Changes

def drain (k : Port) (body : Bool → Code) : Code :=
  .read k Option.isSome (fun o => o.elim .skip body)

theorem stop {s : Store} {k : Port} {body : Bool → Code} (h : s k = []) :
    Run (drain k body) s s 2 := by
  refine Run.exit none (by rw [h]; rfl) rfl ?_
  rw [show pop s k = s by unfold pop set; rw [show (s k).tail = s k by rw [h]; rfl]; exact Function.update_eq_self _ _]
  exact .skip _

theorem more {s u v : Store} {k : Port} {body : Bool → Code} {i j : ℕ} {b : Bool}
    (h : (s k).head? = some b) (a : Run (body b) (pop s k) u i)
    (c : Run (drain k body) u v j) : Run (drain k body) s v (i+j+1) :=
  Run.repeat (some b) h rfl a c

end CubicHP.Machine.Stack
