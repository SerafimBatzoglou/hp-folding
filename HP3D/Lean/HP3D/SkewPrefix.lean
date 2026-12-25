module

public import HP3D.SkewWidths

/-! On cutting a gap word, only one run changes. Even the longest such run contributes at most two holes in a column prefix. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem concat (r : Bool) (l : List ℕ) :
    ∃ q, ∀ v : List ℕ, pattern r (l++v)=pattern r l++pattern q v := by
  induction l generalizing r with
  | nil => exact ⟨r,fun _ => rfl⟩
  | cons m l ih =>
    by_cases h : nonsingle m
    · obtain ⟨q,e⟩ := ih (!r)
      exact ⟨q,fun v => by simp only [List.cons_append,pattern,h,ite_true,e,List.append_assoc]⟩
    obtain ⟨q,e⟩ := ih r
    exact ⟨q,fun v => by simp only [List.cons_append,pattern,ite_eq_right h,e]⟩

theorem initial (r : Bool) (m : ℕ) (v : List ℕ) {n : ℕ} (h : n ≤ width m) :
    holes ((pattern r (m::v)).take n) ≤ 2 := by
  obtain ⟨q,e⟩ := concat r [m]
  have g := measure [m] r
  have d : (pattern r [m]).length = width m := by simp [g.1,Depth.collect]
  rw [show m::v=[m]++v by rfl,e,List.take_append_of_le_length (by rwa [d])]
  have k := holes_append ((pattern r [m]).take n) ((pattern r [m]).drop n)
  rw [List.take_append_drop,g.2] at k
  simp only [Depth.collect,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  have := bounded m
  omega

theorem before (r : Bool) (a b : Gaps) (x : ℕ) (h : x ≤ cols a) (e : cols a ≤ x+5) :
    gaps a ≤ holes ((pattern r (sizes 1 (a++b))).take x)+7 ∧
    holes ((pattern r (sizes 1 (a++b))).take x) ≤ gaps a+2 := by
  obtain ⟨u,v,m,y,_,g,_,l⟩ := Columns.splice a b
  obtain ⟨q,d⟩ := concat r u
  have k : width m ≤ width (m+y) := by
    simp only [width,nonsingle,middle,decide_eq_true_eq]; split_ifs <;> omega
  have a' : cols a=(pattern r u).length+width m ∧ gaps a=holes (pattern r u)+blank m := by
    simp [cols,gaps,g,(measure u r).1,(measure u r).2,Depth.collect]
  rw [l,d,List.take_append,holes_append]
  have c := initial q (m+y) v (n:=x-(pattern r u).length) (by omega)
  have y := holes_append ((pattern r u).take x) ((pattern r u).drop x)
  rw [List.take_append_drop] at y
  have t : holes ((pattern r u).drop x) ≤ ((pattern r u).drop x).length :=
    List.countP_le_length
  rw [List.length_drop] at t
  have := bounded m
  omega

end HP3D.Profile.Runs.Skew
