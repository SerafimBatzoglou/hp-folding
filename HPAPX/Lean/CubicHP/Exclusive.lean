module

public import CubicHP.Outer

/-! A second supply leaf would bring its own return, necessarily at
    the unique owner. That fixes both outer occurrences as well. -/
@[expose] public section
namespace CubicHP.Row.Frame
open Spell
variable {g m B n n' d : ℕ} {ss : List Strand} {ds es : List ℕ} {gs hs : List Gate}
  {z : Row B gs ds} {y : Row B hs es}
  {f : Fold (word g m ss)} {i j k a b x : Idx (word g m ss)}

theorem same (p : z.Frame f n i j k) (q : y.Frame f n' a j b) : i = a ∧ k = b := by
  obtain ⟨rfl,eq,lev⟩ := p.returnAt.unique q.returnAt
  have e : ds = es := congrArg Strand.gates eq
  subst es
  obtain ⟨_,u,v⟩ := z.same_passes y lev
  have l := p.firstAt
  have r := p.thirdAt
  rw [u] at l
  rw [v] at r
  exact ⟨l.det q.firstAt,r.det q.thirdAt⟩

theorem exclude (p : z.Frame f n i j k) (role : Roles B ss)
    (c : Clear f (210*B+202) (f.pos j))
    (leaf : x ∈ leaves g m ss) (adj : Adj (f.pos x) (f.pos j))
    (a : Occurs x n' ⟨false,es⟩ d) (lay : Layout B hs es)
    (range : ∀ t ∈ es, t ≤ 4) : x = i ∨ x = k := by
  obtain ⟨lookup,lt⟩ := a.lookup
  obtain ⟨v,hit⟩ := lay.outer (i := d) lt (a.black_middle leaf).2
  obtain ⟨u,hu⟩ := occurs_at g m lookup (v.order.2.1.le.trans v.order.2.2)
  have := v.order
  have := v.bounds
  have near := a.near hu f range (r := 4*B) (by omega) (by omega)
  have nearby : Clear f (100*B+200) (f.pos u) :=
    c.near (box_add (adj_box (adj_symm adj)) near)
  obtain ⟨a',b',alt⟩ := v.frame role lookup hu nearby
  have own : u ∈ owners f x := by
    refine mem_owners.mpr ⟨alt.firstSide.hub,?_⟩
    rcases hit with rfl|rfl
    · rw [a.det alt.firstAt]
      exact adj_symm alt.firstSide.adj
    · rw [a.det alt.thirdAt]
      exact adj_symm alt.thirdSide.adj
  have out : x ∉ overlap f := fun h =>
    c.single _ h (box_mono (adj_box (adj_symm adj)) (by omega))
  obtain rfl := owner_unique leaf out (mem_owners.mpr ⟨p.firstSide.hub,adj⟩) own
  obtain ⟨rfl,rfl⟩ := p.same alt
  rcases hit with rfl|rfl
  · exact .inl (a.det alt.firstAt)
  · exact .inr (a.det alt.thirdAt)

end CubicHP.Row.Frame
