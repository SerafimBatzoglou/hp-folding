module

public import FccHP.AtGate

/-! In the clean interior every P site with just one opposite neighbor
carries a real maximal piece and has one PP partner. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  {x y d v p a u : Site} {l g : ℤ → ℤ}

theorem Local.arm (ok : f.Local L R T x (n+4*M)) (room : n+4*M+6 ≤ R/4)
    (h : f.Bounded x d v p a (R/4) k M l g) (near : y ∈ box n x) (s : f.Sole u y) :
    ∃ A : f.Post L R T, A.dock.d = u ∧ f.pos A.b.start = y ∧
      f.pos A.i ∈ box (n+M) x := by
  have good := h.slab.clean y (box_mono near (by omega))
  obtain ⟨b,eq⟩ := h.at_white (box_mono near (by omega)) s.1 (good.sole_mark s.2)
  have near' : f.pos b.start ∈ box n x := by rw [eq]; exact near
  have t := box_add near' (f.finish_near b)
  obtain ⟨i,c,e⟩ := h.tied b.finish (box_mono t (by omega)) b.black b.stop
  have attach : b.finish ∈ bonded i := Finset.mem_filter.mpr ⟨b.black,along_symm e⟩
  have close := box_add near' (box_symm (f.piece_near attach))
  have active := ok _ c (box_mono close (by omega))
  obtain ⟨D⟩ := active.docks b attach
  obtain ⟨tag,leg⟩ := active.program.assigned attach
  rw [← eq] at s
  have normal : f.Sole D.d (f.pos b.start) := (D.gate (by omega)).sole
  exact ⟨⟨i,b,tag,leg,D,active.clock⟩,normal.unique s,eq,close⟩

theorem Local.pp (ok : f.Local L R T x (n+4*M)) (room : n+4*M+6 ≤ R/4)
    (scale : Scale R T M) (h : f.Bounded x d v p a (R/4) k M l g)
    (near : y ∈ box n x) (s : f.Sole u y) :
    f.AtGate L R T u y ∧
    ∃ z, f.PPBond y z ∧ (f.AtGate L R T u z ∨ f.AtGate L R T (-u) z) := by
  obtain ⟨A,norm,eq,close⟩ := ok.arm room h near s
  obtain ⟨B,edge,_,_⟩ := A.partner (by omega) (ok.shift close (by omega))
  refine ⟨⟨A,norm,eq⟩,f.pos B.b.start,by rw [← eq]; exact PPBond.of_edge edge,?_⟩
  rcases A.dock.physical_join B.dock (by have := L.large; omega)
    L.bounds scale.large scale.align edge with ⟨same,_⟩|⟨_,_,_,op⟩
  · exact .inl ⟨B,same.trans norm,rfl⟩
  · exact .inr ⟨B,by rw [op.normal,norm],rfl⟩

end FccHP.Fold
