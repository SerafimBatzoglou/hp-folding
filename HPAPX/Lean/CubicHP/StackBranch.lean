module

public import CubicHP.StackPair

/-! Each branch needs a running time guarantee only on its own promised inputs. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def drop := Code.read .data (fun _ => false) (fun _ => .skip)
def conditional (p q : Code) :=
  drop ;;ₛ Code.read .data (fun _ => false) fun a =>
    drop ;;ₛ if a.getD false then p else q

theorem drop_run (b : Bool) (x f : Tape) : Run drop (ready (b::x) f) (ready x f) 2 := by
  refine Run.exit (some b) rfl rfl ?_
  unfold ready
  rw [pop_data]
  exact .skip _

theorem conditional_run {p q : Code} {b : Bool} {x y : Tape} {n : ℕ}
    (a : Acts (if b then p else q) x y n) :
    Acts (conditional p q) (pairBits [b] x) y (n+7) := by
  intro f
  obtain ⟨t,ht,h⟩ := a f
  have g := (drop_run false x f).seq h
  have w : Run (Code.read .data (fun _ => false) fun o =>
      drop ;;ₛ if o.getD false then p else q) (ready (b::false::x) f) (ready y f)
      (2+t+1+1) := by
    refine Run.exit (some b) rfl rfl ?_
    unfold ready
    rw [pop_data]
    exact g
  exact ⟨_,by omega,(drop_run true _ _).seq w⟩

theorem Fast.branch {U R : Type} {k : U → R} {x y : U → Tape} {b : U → Bool}
    (test : Fast k x (fun u => [b u]))
    (yes : Fast (fun u : {v // b v = true} => k u.val) (fun u => x u.val) (fun u => y u.val))
    (no : Fast (fun u : {v // b v = false} => k u.val) (fun u => x u.val) (fun u => y u.val)) :
    Fast k x y := by
  apply (test.pair (.refl k x)).trans
  obtain ⟨p,a⟩ := yes
  obtain ⟨q,c⟩ := no
  refine ⟨conditional p q,fun r => ?_⟩
  obtain ⟨P,d⟩ := a r
  obtain ⟨Q,e⟩ := c r
  refine ⟨P + Q + C 7,fun u key => ?_⟩
  simp only [eval_add,eval_C]
  apply conditional_run
  have le : (x u).length ≤ (pairBits [b u] (x u)).length := by rw [pairBits_length]; omega
  split
  next h => exact (d ⟨u,h⟩ key).weaken ((eval_mono_nat P le).trans (Nat.le_add_right _ _))
  next h =>
    exact (e ⟨u,Bool.eq_false_iff.mpr h⟩ key).weaken
      ((eval_mono_nat Q le).trans (Nat.le_add_left _ _))

end CubicHP.Machine.Stack
