module

public import CubicHP.RowFrame

/-! Every possible competing black supply occurrence must be a
    first or third visit, also in the single-level case. -/
@[expose] public section
namespace CubicHP
open Spell

variable {B g m n i : ℕ} {ds : List ℕ} {gs : List Gate} {ss : List Strand}
  {s : Strand} {j : Idx (word g m ss)}

theorem Layout.length (lay : Layout B gs ds) : ds.length = 3*gs.length+2 := by
  induction lay with
  | last => rw [passes_length,inactive_length]
  | more _ _ _ ih =>
    rw [List.length_append,passes_length,List.length_cons,ih,
      List.length_append,inactive_length,List.length_cons]
    omega

theorem Layout.outer (lay : Layout B gs ds) (lt : i ≤ ds.length)
    (even : span (ds.take i) % 2 = 0) :
    ∃ z : Row B gs ds, i = z.first ∨ i = z.third := by
  rw [lay.length] at lt
  obtain ⟨s,a,ha,eq⟩ := lay.locate (i := i/3) (by omega)
  have cnt := s.count
  have vis : Visit B ds i s.u s.l s.v :=
    ⟨s.full,s.plain,s.short,s.even,s.start,s.stop,by omega,by rw [passes_length]; omega⟩
  have bound := vis.parity
  by_cases first : i ≤ s.u.length + s.l.length
  · exact ⟨⟨s,i-s.u.length,by omega⟩,.inl (by simp only [Row.first]; omega)⟩
  · exact ⟨⟨s,i-(s.u.length+2*(s.l.length+1)),by omega⟩,.inr (by simp only [Row.third]; omega)⟩

theorem Spell.Occurs.lookup (a : Occurs j n s i) : ss[n]? = some s ∧ i ≤ s.gates.length := by
  obtain ⟨pre,post,l,r,h,rfl,rfl⟩ := a
  constructor
  · rw [h.strand,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · rw [h.gates,List.length_append]
    omega

theorem Spell.Occurs.black_middle (a : Occurs j n s i)
    (leaf : j ∈ leaves g m ss) :
    s.white = false ∧ span (s.gates.take i) % 2 = 0 := by
  obtain ⟨_,_,_,_,d,_,rfl⟩ := a
  rw [d.gates,List.take_left]
  exact d.roster_iff.mp leaf

theorem leaf_occurs (leaf : j ∈ leaves g m ss) :
    ∃ n s i, Occurs j n s i ∧ s.white = false := by
  obtain ⟨_,_,_,_,_,h,col,_⟩ := mem_catalog.mp (mem_roster.mp leaf)
  exact ⟨_,_,_,⟨_,_,_,_,h,rfl,rfl⟩,col⟩

end CubicHP
