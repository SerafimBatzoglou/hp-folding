module

public import HP3D.SixPayment

/-! All runs except the two touching the ends of a gap segment survive unchanged. Control the column coordinates after discarding those two runs. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

def Potential (p : Price) := ∀ i : ℕ, selected p i ≤ 2

theorem middle (a b c : Gaps) {p : Price} (e : Potential p) :
    Runs.total (sizes 1 b) p ≤ 4 ∨
    ∃ x y z, sizes 1 (a++b++c) = x++y++z ∧
      Columns.span a ≤ emitted x ∧ emitted (x++y) ≤ Columns.span (a++b) ∧
      Runs.total (sizes 1 b) p ≤ Runs.total y p + 4 := by
  obtain ⟨u,v,i,j,_,s,d,g⟩ := splice a b
  rcases List.eq_nil_or_concat v with rfl|⟨y,k,rfl⟩
  · left
    simp [d,Runs.total]
    linarith only [e (1+j)]
  rw [List.concat_eq_append] at g d
  obtain ⟨u',z,t,h,_,f,_,r⟩ := splice (a++b) c
  rw [g,← List.cons_append,← List.append_assoc] at f
  have l := congrArg List.length f
  simp only [List.length_append,List.length_singleton] at l
  obtain ⟨rfl,_⟩ := List.append_inj f (by rw [List.length_append]; omega)
  right
  refine ⟨u++[i+j],y,(t+h)::z,by rw [r]; simp,?_,?_,?_⟩
  · have := increasing i (i+j) (by omega)
    simp [Columns.span,s,emitted]
    omega
  · simp [Columns.span,g,emitted]
  simp [d,Runs.total]
  linarith only [e (1+j), e k]

theorem groups {l : List Chunk} {a b c : Gaps} {p : Price} (e : Potential p)
    (h : (sizes 1 (a++b++c)).filter active = l.map Chunk.m) :
    Runs.total (sizes 1 b) p ≤ 4 ∨
    ∃ x y z : List Chunk, l=x++y++z ∧
      Columns.span a ≤ tally Chunk.n x ∧ tally Chunk.n (x++y) ≤ Columns.span (a++b) ∧
      Runs.total (sizes 1 b) p ≤ (y.map (fun u => p (.run u.m))).sum + 4 := by
  rcases middle a b c e with g|⟨x,y,z,r,i,j,k⟩
  · exact .inl g
  rw [r,List.filter_append,List.filter_append] at h
  obtain ⟨t,z',rfl,h',_⟩ := List.map_eq_append_iff.mp h.symm
  obtain ⟨x',y',rfl,f,g⟩ := List.map_eq_append_iff.mp h'
  refine .inr ⟨x',y',z',rfl,?_,?_,?_⟩
  · rw [← passive,← f] at i
    unfold emitted at i
    rw [List.map_map] at i
    exact i
  · rw [← passive,List.filter_append,← h'] at j
    unfold emitted at j
    rw [List.map_map] at j
    exact j
  rw [selected_total p y,← g,List.map_map] at k
  exact k

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
