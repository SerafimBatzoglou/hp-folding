module

public import SquareHP.InventoryBounds

/-! Supply all small-piece conditions of the decoder for every
    surviving token and cover in an arbitrary strip packing. -/
@[expose] public section
namespace SquareHP.Strip.Inventory.Ordered
variable {ι : Type} [LinearOrder ι] {B : Inventory ι} {e : ℤ} {i : ι}
  {D : Finset ι} {p : ι → ℕ → Site} {v : ι → Site}
  (O : B.Ordered e) (G : Packing B.I D B.len B.rad p v B.Q B.Z e) (u : i ∉ D)
include O G

include u in
theorem token_info (h : i ∈ B.T) :
    Minor (B.len i) (B.rad i) (p i) (B.span p v i) B.Q B.Z e ∧
    (B.diagram p v D e).Token i := by
  have m := Finset.mem_union_left B.C h
  have g := G.tangent (small_mem m) u
  have c := O.entry _ h
  simp only [len,rad,ite_eq_right (O.outside m),ite_eq_left h] at g
  obtain ⟨b,s,w,_⟩ := token_span O.scale c g
  obtain ⟨z,a,t,y,r⟩ := token_tip O.scale c g
  constructor
  · simpa only [len,rad,span,ite_eq_right (O.outside m),ite_eq_left h] using b
  constructor <;>
    simp only [Diagram.Has,diagram,len,rad,span,ite_eq_right (O.outside m),ite_eq_left h]
  · exact s.ge
  · exact z
  · exact a
  · exact t
  · exact y
  · exact w
  · exact r

include u in
theorem cover_info (h : i ∈ B.C) :
    Minor (B.len i) (B.rad i) (p i) (B.span p v i) B.Q B.Z e ∧
    510*B.Z ≤ (B.span p v i).hi-(B.span p v i).lo := by
  have m := Finset.mem_union_right B.T h
  have g := G.tangent (small_mem m) u
  simp only [len,rad,span,ite_eq_right (O.outside m),ite_eq_right (O.not_token h)] at g ⊢
  have q := cover_span O.scale g
  exact ⟨q.1,q.2.ge⟩

theorem small_pieces : Frames.SmallPieces (B.T ∪ B.C) B.I D (B.span p v) B.len B.rad p B.Q B.Z e := by
  have one (j) (h : j ∈ B.T ∪ B.C) (k : j ∉ D) :
      Minor (B.len j) (B.rad j) (p j) (B.span p v j) B.Q B.Z e := by
    rcases Finset.mem_union.mp h with a|a
    · exact (O.token_info G k a).1
    · exact (O.cover_info G k a).1
  exact ⟨fun _ m => small_mem m,fun j h k => (one j h k).wide,
    fun j h k => (one j h k).within,fun j h k => (one j h k).size,
    fun j h k => (one j h k).cover⟩

end SquareHP.Strip.Inventory.Ordered
