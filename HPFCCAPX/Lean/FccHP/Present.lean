module

public import FccHP.Gate

/-! Present both P tips incident to a surviving center in its own chart.
No assumptions on the placement of the word are needed. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {R T k M N : ℕ} {i : Idx w} {S : Finset (Idx w)}
  {d v p q : Site} {l u : ℤ → ℤ}

def Presented (f : Fold w) (S : Finset (Idx w)) (R T N k M : ℕ) (i : Idx w) :=
  ∀ b : Piece w k M, b.finish ∈ bonded i → Nonempty (f.Gate S R T N b.start)

theorem Bounded.present (a : f.Bounded (f.pos i) d v p q N k M l u)
    (out : f.pos i ∉ f.stripZone (S.image f.pos) R T) (room : 2*M+6 ≤ N)
    (clock : f.CommonClock k M i) : f.Presented S R T N k M i := by
  obtain ⟨y,t,h⟩ := a.sees (by unfold Panel.Margin; omega)
    (j := 0) (by unfold Panel.Margin; omega) a.toStrip.origin_marker
  have eq : f.pos i = Rising.middle (f.pos i) d v p l 0 0 := by
    rw [a.axis_site,zero_zsmul,add_zero]
  have good := (clock _ _ _ _ _ _ _ _ _ _ _ _ a h eq).1
  intro b attach
  have near := f.piece_near attach
  rcases good _ attach with ⟨c,e,r⟩|⟨c,e,r⟩
  · have same := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    subst c
    have pk := (a.toStrip.peaks (by have := h.start; unfold Deep at this; omega) h.left.left).2
    obtain ⟨g,_⟩ := a.slab.bottom.gate_of_near out (by omega) pk near r.begins
    exact ⟨g⟩
  · have same := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    subst c
    have pk := (a.toStrip.peaks (by have := h.stop; unfold Deep at this; omega) h.right.right).1
    obtain ⟨g,_⟩ := a.slab.top.gate_of_near out (by omega) pk near r.begins
    exact ⟨g⟩

theorem present_center (a : Center i) (lo : 15390 ≤ R)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (space : 2*M+6 ≤ N) (seeds : pieceSeeds w k M ⊆ S)
    (out : i ∉ f.discarded S R T) (clock : f.CommonClock k M i) :
    f.Presented S R T N k M i := by
  obtain ⟨d,v,p,q,l,u,b⟩ := center_bounded a lo le room length wide seeds out
  have miss : f.pos i ∉ f.stripZone (S.image f.pos) R T :=
    fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact b.present miss space clock

end FccHP.Fold
