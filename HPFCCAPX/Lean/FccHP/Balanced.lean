module

public import FccHP.Matching

/-! Exclusion of balanced FCC tetrahedra in a clean one-step neighborhood. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y a b : Site}

def NearGood (f : Fold w) (x : Site) := ∀ u, Touch x u → f.Good u

theorem NearGood.self (h : f.NearGood x) : f.Good x := h x (Or.inl rfl)

theorem NearGood.at_adj (h : f.NearGood x) (a : Adj x y) : f.Good y := h y (Or.inr a)

/-- If neither endpoint of a mixed edge has any mark in the tetrahedron,
the marks on the other tetrahedron of that edge violate no_two_marks. -/
theorem free_endpoints (q : Tet x y a b)
    (gx : f.NearGood x) (gy : f.NearGood y) (cross : f.Opp x y)
    (edge : y ∉ f.marks x) (xa : a ∉ f.marks x) (xb : b ∉ f.marks x)
    (ya : a ∉ f.marks y) (yb : b ∉ f.marks y) : False := by
  obtain ⟨u,m,hu⟩ := gx.self.covers (f.mem_opps.mpr ⟨q.xy,cross⟩)
  obtain ⟨v,n,hv⟩ := gy.self.covers (f.mem_opps.mpr ⟨adj_symm q.xy,f.opp_symm cross⟩)
  have cu : u ∈ common x y := mem_common.mpr ⟨mark_adj m,
    adj_symm (hu.resolve_left (fun e => edge (e.symm ▸ m)))⟩
  have cv : v ∈ common x y := mem_common.mpr ⟨adj_symm
    (hv.resolve_left (fun e => edge (f.marks_symm (e.symm ▸ n)))),mark_adj n⟩
  obtain ⟨z,t,d⟩ := q.other
  have row {i : Site} (c : i ∈ common x y) (l : i ≠ a) (r : i ≠ b) : i = z ∨ i = t :=
    ((d.cases c).resolve_left l).resolve_left r
  have ne : u ≠ v := fun e => cross.not_both (mark_opp m) (e.symm ▸ mark_opp n)
  have uv : Adj u v := by
    rcases row cu (fun e => xa (e ▸ m)) (fun e => xb (e ▸ m)) with rfl|rfl <;>
      rcases row cv (fun e => ya (e ▸ n)) (fun e => yb (e ▸ n)) with e|e
    · exact (ne e.symm).elim
    · exact e.symm ▸ d.second.ab
    · exact e.symm ▸ adj_symm d.second.ab
    · exact (ne e.symm).elim
  obtain ⟨xu,yu⟩ := mem_common.mp cu
  obtain ⟨xv,yv⟩ := mem_common.mp cv
  exact no_two_marks ⟨q.xy,xu,xv,yu,yv,uv⟩ gx.self gy.self
    (gx.at_adj xu) (gy.at_adj yv) cross m n

/-- A marked edge and a split opposite edge force a nearby defect. -/
theorem no_internal (q : Tet x y a b) (gx : f.NearGood x) (gy : f.NearGood y)
    (ga : f.NearGood a) (gb : f.NearGood b) (s : f.Opp a b) (m : y ∈ f.marks x) : False := by
  have rev := f.marks_symm m
  obtain ⟨xa,xb⟩ := gx.self.matching q m s
  obtain ⟨ya,yb⟩ := gy.self.matching q.swap rev s
  by_cases h : b ∈ f.marks a
  · rcases s.either x with p|p
    · exact no_two_marks q.pivot gx.self ga.self gy.self gb.self (f.opp_symm p) m h
    · exact no_two_marks q.flip.pivot gx.self gb.self gy.self ga.self
        (f.opp_symm p) m (f.marks_symm h)
  · exact free_endpoints q.exchange ga gb s h
      (fun e => xa (f.marks_symm e)) (fun e => ya (f.marks_symm e))
      (fun e => xb (f.marks_symm e)) (fun e => yb (f.marks_symm e))

/-- Any choice of two disjoint mixed edges in a tetrahedron exhibits
the prohibited two-against-two coloring. -/
theorem no_balanced (q : Tet x y a b) (gx : f.NearGood x) (gy : f.NearGood y)
    (ga : f.NearGood a) (gb : f.NearGood b) (c : f.Opp x y) (s : f.Opp a b) : False := by
  have swapColor {p r i j : Site} (d : f.Opp p r) (e : f.Opp i j)
      (m : i ∈ f.marks p) : f.Opp r j := by
    rcases d.either j with u|u
    · exact ((mark_opp m).not_both u e).elim
    · exact u
  apply free_endpoints q gx gy c
  · exact no_internal q gx gy ga gb s
  · exact fun m => no_internal q.pivot gx ga gy gb (swapColor c s m) m
  · exact fun m => no_internal q.flip.pivot gx gb gy ga (swapColor c (f.opp_symm s) m) m
  · exact fun m => no_internal q.swap.pivot gy ga gx gb (swapColor (f.opp_symm c) s m) m
  · exact fun m => no_internal q.swap.flip.pivot gy gb gx ga
      (swapColor (f.opp_symm c) (f.opp_symm s) m) m

end FccHP.Fold
