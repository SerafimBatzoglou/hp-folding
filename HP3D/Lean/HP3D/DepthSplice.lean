module

public import HP3D.DepthRates

/-! A cut changes at most two runs. The chosen widths need not be monotone, but their rounding error and the discrepancy of all level counts stay bounded. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

theorem shifted (j x y : ℕ) :
    (emit j x).length ≤ (emit j (x+y)).length+2048 ∧
    (emit j (x+y)).length ≤ (emit j x).length+(emit j (1+y)).length+3072 ∧
    (emit j x).length+(emit j (1+y)).length ≤ (emit j (x+y)).length+3073 := by
  have a := width_close j x
  have b := width_close j (x+y)
  have c := width_close j (1+y)
  have p : 0 < (key j).k := by have := (Key.data (member j)).1; omega
  have step (s t r : ℕ) (e : s*(key j).k ≤ t*(key j).k+r) : s ≤ t+r := by
    have v := Nat.le_mul_of_pos_right r p
    rw [← Nat.mul_le_mul_right_iff p,Nat.add_mul]
    omega
  refine ⟨step _ _ _ (by omega),step _ _ _ ?_,step _ _ _ ?_⟩ <;> rw [Nat.add_mul] <;> omega

theorem combine (j i : ℕ) (a b : Gaps) :
    (stream j (a++b)).length ≤ (stream j a).length+(stream j b).length+3072 ∧
    (stream j a).length+(stream j b).length ≤ (stream j (a++b)).length+3073 ∧
    layer (stream j a) i+layer (stream j b) i ≤ layer (stream j (a++b)) i+3113 := by
  obtain ⟨u,v,x,y,_,f,g,h⟩ := Columns.splice a b
  have c := shifted j x y
  simp only [stream_eq,f,g,h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append,layer,List.countP_append]
  by_cases t : i < (key j).k
  · have d := almost j (x+y) i t
    unfold layer at d
    have := List.countP_le_length (p:=Post.has i) (l:=emit j x)
    have := List.countP_le_length (p:=Post.has i) (l:=emit j (1+y))
    omega
  have d := few j x i (by omega)
  have e := few j (1+y) i (by omega)
  unfold layer at d e
  omega

theorem extend (j : ℕ) (a : Gaps) (d : ℕ) :
    (stream j (a++[d])).length ≤ (stream j a).length+3074 := by
  have := stream_size j [d]
  have := (combine j 0 a [d]).1
  simp only [List.length_singleton] at *
  omega

end

end HP3D.Profile.Runs.Depth
