module

public import CubicHP.StackHistory

/-! Map a Boolean function bitwise, and assemble or project encoded words. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin

def mapWork (f : Bool → Bool) := drain .data fun b => .put .work (f b)

theorem map_run (g : Bool → Bool) (x w f : Tape) :
    Run (mapWork g) (pack x w f [])
      (pack [] ((x.map g).reverse ++ w) f []) (2*x.length+2) := by
  induction x generalizing w with
  | nil => exact stop rfl
  | cons b x ih =>
    have h := ih (g b::w)
    rw [List.length_cons,show 2*(x.length+1)+2 = 1+(2*x.length+2)+1 by omega]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply more (b := b) rfl _ h
    rw [pop_data]
    exact put_work _ _ _ _ _

theorem map_acts (g : Bool → Bool) (x : Tape) :
    Acts (mapWork g ;;ₛ send .work .data) x (x.map g) (4*x.length+5) := by
  intro f
  have a := map_run g x [] f
  have b := work_data [] (x.map g).reverse f []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at a b
  exact ⟨_,by omega,a.seq b⟩

namespace Fast
variable {U R : Type} {k : U → R} {x y z : U → Tape} {b : U → Bool}

theorem map (a : Fast k x y) (g : Bool → Bool) :
    Fast k x (fun u => (y u).map g) :=
  a.trans (linear _ 4 5 (fun _ => map_acts g _))

theorem cons (a : Fast k x (fun u => [b u])) (t : Fast k x y) :
    Fast k x (fun u => b u :: y u) := a.append t

theorem first (a : Fast k x (fun u => pairBits (y u) (z u))) : Fast k x y :=
  a.trans (fst k y z)

theorem second (a : Fast k x (fun u => pairBits (y u) (z u))) : Fast k x z :=
  a.trans (snd k y z)

end Fast

end CubicHP.Machine.Stack
