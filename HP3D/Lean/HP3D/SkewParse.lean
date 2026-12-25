module

public import HP3D.SkewWalk

/-! Parse the gap word itself into a traversable subword. A singleton H before the first retained run stays in the prefix, and a singleton between two runs is routed by the intervening word. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def Parsed (l : List Bool) (a : Gaps) :=
  ∃ (x w y : Gaps) (p q : ℤ), a=x++w++y ∧ Row l w p q

theorem parse (r : Bool) (a : Gaps) :
    pattern r (sizes 1 a)=[] ∨ Parsed (pattern r (sizes 1 a)) a := by
  induction a using Parse.by_runs generalizing r with
  | last m h =>
    rw [Parse.single h,pattern]
    by_cases g : nonsingle m
    · rw [ite_eq_left g,pattern,List.append_nil]
      exact .inr ⟨[],_,[],_,_,by simp,row r (of_decide_eq_true g)⟩
    rw [ite_eq_right g]
    exact .inl rfl
  | more m k a h d ih =>
    rw [Parse.more h d,pattern]
    by_cases g : nonsingle m
    · rw [ite_eq_left g]
      have p := row r (of_decide_eq_true g)
      rcases ih (!r) with w|⟨x,u,y,b,c,v,t⟩
      · rw [w,List.append_nil]
        exact .inr ⟨[],_,k::a,_,_,by simp,p⟩
      have e : 2 ≤ Lower.span (k::x) := by simp [Lower.span,body]; omega
      exact .inr ⟨[],_,y,_,_,by rw [v]; simp,p.join t e⟩
    rw [ite_eq_right g]
    rcases ih r with w|⟨x,u,y,b,c,v,t⟩
    · exact .inl w
    exact .inr ⟨solid m++k::x,u,y,_,_,by rw [v]; simp,t⟩

theorem parsed (r : Bool) (a : Gaps) (h : 0 < cols a) :
    Parsed (pattern r (sizes 1 a)) a := by
  rcases parse r a with g|g
  · have t := (measure (sizes 1 a) r).1
    rw [g,List.length_nil] at t
    exact (h.ne t).elim
  exact g

end HP3D.Profile.Runs.Skew
