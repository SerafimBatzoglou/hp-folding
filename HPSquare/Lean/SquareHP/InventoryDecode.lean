module

public import SquareHP.InventoryFrame

/-! Recovery from a packing of the literal piece lists. No assumptions
    about section endpoints, hits, or the label of a home are needed. -/
@[expose] public section
namespace SquareHP.Strip.Inventory.Ordered
variable {ι : Type} [LinearOrder ι] {B : Inventory ι} {e : ℤ} {i : ι}
  {D : Finset ι} {p : ι → ℕ → Site} {v : ι → Site}
  (O : B.Ordered e) (G : Packing B.I D B.len B.rad p v B.Q B.Z e)
include O G

theorem shape (m : i ∈ B.F) (u : i ∉ D) : (B.diagram p v D e).Shape i := by
  have A := O.drawn G m u
  have transfer (s : Section) (r : ℤ) (h : (B.track p v i).BarInfo s r) :
      (B.diagram p v D e).Bar i s r := by
    refine ⟨?_,?_,h.size,h.length⟩
    · simp only [Diagram.Has,diagram,len,rad,ite_eq_left m]
      exact h.used
    · simpa only [diagram,span,ite_eq_left m] using h.level
  obtain ⟨l,r,x,y⟩ := A.boundaries
  refine ⟨fun b => transfer _ _ (A.ends b),?_,?_,x,y,A.short,
    fun b => transfer _ _ (A.dividers b),A.divider_inside,O.order G m u,?_⟩
  · simpa only [diagram,span,ite_eq_left m] using l
  · simpa only [diagram,span,ite_eq_left m] using r
  intro j h
  obtain ⟨a,k⟩ := O.indexed G m u j h
  simp only [Diagram.Has,diagram,span,len,rad,ite_eq_left m]
  exact ⟨a,k.used,k.level,k.within,k.size,k.length⟩

theorem valid : (B.diagram p v D e).Valid := by
  have s := O.scale
  refine ⟨G,O.frames G,O.small_pieces G,s.error,?_,s.tolerance,s.trim,?_,O.apart,
    O.types,O.distinct,O.spacing,fun _ m => (O.entry _ m).lower,
    fun _ m => O.three m,fun _ m u => O.shape G m u,fun _ m u => (O.token_info G u m).2,
    fun _ m u => (O.cover_info G u m).2⟩
  · change 7*e < 2*B.Z
    obtain ⟨_,_,_,_,_,_,_⟩ := s
    omega
  change B.a ≤ B.Z
  obtain ⟨_,_,_,_,_,_,_⟩ := s
  omega

theorem recover {q : ℕ} (tokens : B.T.card = 3*q) (covers : B.C.card+q = B.F.card)
    (trim : 2*e+2*B.a*B.F.card ≤ B.Z) :
    Occupancy.Matching B.F B.triple (B.diagram p v D e).decode ∧
    q ≤ (B.diagram p v D e).decode.card + 338 + 60*D.card := by
  apply (O.valid G).recover tokens covers trim
  change 0 ≤ B.total+4000*B.Z
  have := O.total_bounds.1
  have := O.scale.pos
  have := mul_nonneg (show 0 ≤ 688*B.Z by omega) (show 0 ≤ (B.F.card:ℤ) by omega)
  omega

end SquareHP.Strip.Inventory.Ordered
