module

public import CubicHP.StackIterate

/-! Read the first bit, drop it, perform a guarded choice or compare with a fixed string. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin

def look (f : Option Bool → Bool) :=
  Code.read .data (fun _ => false) fun a => clear .data ;;ₛ .put .data (f a)

theorem look_run (f : Option Bool → Bool) (x : Tape) :
    Acts (look f) x [f x.head?] (2*x.length+5) := by
  intro w
  have h := (clear_data x.tail [] w).seq (put_data _ _ _ _ (f x.head?))
  refine ⟨2*x.tail.length+2+1+1+1,by simp,Run.exit x.head? rfl rfl ?_⟩
  unfold ready
  rw [pop_data]
  exact h

namespace Fast
variable {U R : Type} {k : U → R} {x y z : U → Tape}

theorem inspect (h : Fast k x y) (f : Option Bool → Bool) :
    Fast k x (fun u => [f (y u).head?]) :=
  h.trans (linear (look f) 2 5 fun _ => look_run _ _)

theorem tail (h : Fast k x y) : Fast k x (fun u => (y u).tail) := by
  apply h.trans
  apply linear drop 0 2
  intro u w
  simp only [Nat.zero_mul,Nat.zero_add]
  cases y u with
  | cons b t => exact ⟨2,le_rfl,drop_run b t w⟩
  | nil =>
    refine ⟨2,le_rfl,Run.exit none rfl rfl ?_⟩
    unfold ready
    rw [pop_data]
    exact .skip _

theorem guard {b : U → Bool} (test : Fast k x (fun u => [b u]))
    (yes : Fast k x y) (no : Fast k x z) :
    Fast k x (fun u => if b u then y u else z u) := by
  apply test.branch
  · exact (yes.pull Subtype.val).congr fun u => (ite_eq_left u.property).symm
  · exact (no.pull Subtype.val).congr fun u => (ite_eq_right (by simp [u.property])).symm

theorem equals (a : Fast k x y) (z : Tape) :
    Fast k x (fun u => [decide (y u = z)]) := by
  induction z generalizing y with
  | nil =>
    apply (a.inspect (fun o => !o.isSome)).congr
    intro u
    cases y u <;> simp
  | cons b z ih =>
    have h := (a.inspect (fun o => decide (o = some b))).guard
      (ih a.tail) (const k x [false])
    apply h.congr
    intro u
    cases y u with
    | nil => simp
    | cons c cs => by_cases e : c = b <;> simp [e]

end Fast

end CubicHP.Machine.Stack
