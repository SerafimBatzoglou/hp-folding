module

public import HP3D.DepthSplice

/-! Compare a prefix in column coordinates with a prefix in gap coordinates. The estimate includes cuts inside a very long run. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

theorem perturb (u : List Post) (i x y : ℕ) (h : x ≤ y) (g : y ≤ x+3074) :
    layer (u.take x) i ≤ layer (u.take y) i ∧
    layer (u.take y) i ≤ layer (u.take x) i+3074 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have b := List.countP_le_length (p:=Post.has i) (l:=(u.drop x).take r)
  rw [List.length_take] at b
  simp only [layer,List.take_add,List.countP_append]
  omega

theorem split_run (j i x y : ℕ) (v : List Post) :
    let u := (emit j (x+y) ++ v).take (emit j x).length
    layer (emit j x) i ≤ layer u i + 2088 ∧
    layer u i ≤ layer (emit j x) i + 2089 := by
  intro u
  have p := shifted j x y
  have n : layer u i ≤ (emit j x).length := by
    have c : layer u i ≤ u.length := List.countP_le_length
    refine c.trans ?_
    unfold u
    rw [List.length_take]
    exact min_le_left ..
  have a := List.countP_le_length (p:=Post.has i) (l:=emit j x)
  have z := congrArg (List.countP (Post.has i))
    (List.take_append_drop (emit j x).length (emit j (x+y)))
  rw [List.countP_append] at z
  have e := List.countP_le_length (p:=Post.has i) (l:=(emit j (x+y)).drop (emit j x).length)
  rw [List.length_drop] at e
  have c : layer u i =
      layer ((emit j (x+y)).take (emit j x).length) i +
      layer (v.take ((emit j x).length-(emit j (x+y)).length)) i := by
    rw [show u=(emit j (x+y) ++ v).take (emit j x).length from rfl,
      List.take_append,layer,List.countP_append]
    rfl
  have b := List.countP_le_length (p:=Post.has i)
    (l:=v.take ((emit j x).length-(emit j (x+y)).length))
  rw [List.length_take] at b
  by_cases d : i < (key j).k
  · have := almost j x i d
    have := almost j (x+y) i d
    unfold layer at *
    omega
  have := few j x i (by omega)
  have := few j (x+y) i (by omega)
  unfold layer at *
  omega

theorem prefix_bound (j i : ℕ) (a b : Gaps) (x : ℕ) (e : x ≤ (stream j a).length)
    (f : (stream j a).length ≤ x+3074) :
    layer (stream j a) i ≤ layer ((stream j (a++b)).take x) i + 5162 ∧
    layer ((stream j (a++b)).take x) i ≤ layer (stream j a) i + 2089 := by
  obtain ⟨u,v,r,y,_,g,_,l⟩ := Columns.splice a b
  simp only [stream_eq,g,l,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil] at e f ⊢
  have q := split_run j i r y (v.flatMap (emit j))
  have t := perturb (stream j (a++b)) i x _ e f
  simp only [stream_eq,l,List.flatMap_append,List.flatMap_cons,List.length_append] at t
  rw [List.take_add,List.take_left,List.drop_left] at t
  simp only [layer,List.countP_append] at t q ⊢
  omega

end

end HP3D.Profile.Runs.Depth
