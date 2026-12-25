module

public import CubicHP.StackQuadCompute

/-! Apply any two-input Boolean gate at corresponding tape positions. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

theorem zipped (f : Bool → Bool → Bool) (a : Fast k x y) (b : Fast k x z)
    (h : ∀ u, (y u).length = (z u).length) :
    Fast k x (fun u => List.zipWith f (y u) (z u)) := by
  let l := fun u => List.zipWith f (y u) (z u)
  have n : Count k x (fun u => (l u).length) :=
    (Count.len a).congr fun u => by simp only [l,List.length_zipWith,h,min_self]
  have t : Fast k x (fun u => List.ofFn (l u).get) := by
    apply Coding.vector n
    intro W g r j src idx
    have left := ((src.trans (a.pull g)).discard idx).inspect (fun o => o.getD false)
    have right := ((src.trans (b.pull g)).discard idx).inspect (fun o => o.getD false)
    apply (((Selects.bit left).pair (Selects.bit right)).truth (fun q => f q.1 q.2)).congr
    intro w
    have e := (j w).isLt
    simp only [l,List.length_zipWith,lt_min_iff] at e
    simp only [List.head?_drop,List.getElem?_eq_getElem e.1,List.getElem?_eq_getElem e.2,
      Option.getD_some,List.get_eq_getElem,l,List.getElem_zipWith]
  exact t.congr fun u => List.ofFn_get _

def plus (p q : Tape) := List.zipWith (· ^^ ·) p q

theorem addFast (a : Fast k x y) (b : Fast k x z)
    (h : ∀ u, (y u).length = (z u).length) :
    Fast k x (fun u => plus (y u) (z u)) := zipped _ a b h

theorem halfCount (a : Fast k x y) (b : Count k x d)
    (h : ∀ u, (y u).length = 2^(d u+1)) : Count k x (fun u => 2^d u) := by
  apply b.pow2
  exact Coding.within a.size (fun u => by rw [h,pow_succ]; omega)

end CubicHP.Machine.Stack.BinaryTower
