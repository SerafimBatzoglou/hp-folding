module

public import FccHP.Present

/-! Exact offsets in physical coordinates. Use twice the row difference
to avoid a division and take dot products of the H-base displacement. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {R T k M N : ℕ} {i j : Idx w} {S : Finset (Idx w)}
  {x y : Site}

def Panel.Offset (a : f.Panel N) (D : Site) :=
  (dot D a.normal = 6 ∧ dot D a.axis = 0 ∧ dot D a.forward-dot D a.backward = 0) ∨
  (dot D a.normal = 5 ∧ (dot D a.axis = 1 ∨ dot D a.axis = -1) ∧
    (dot D a.forward-dot D a.backward = 2 ∨ dot D a.forward-dot D a.backward = -2))

theorem Panel.offset (a : f.Panel N) (g : a.Across x y) :
    a.Offset (y+a.normal-(x-a.normal)) := by
  have b := a.frame
  have dp := dot_adj b.normal b.up b.shifted
  have dq := dot_adj b.normal b.down b.exchange.shifted
  have vp := dot_adj b.axis b.up b.up'
  have vq := dot_adj b.axis b.down b.down'
  unfold Offset
  rcases g with rfl|rfl|rfl|rfl|rfl <;>
    simp only [dot_sub,dot_add,dot_self b.normal,dot_self b.axis,dot_self b.up,dot_self b.down,
      dot_comm a.forward a.normal,dot_comm a.backward a.normal,dot_comm a.forward a.axis,
      dot_comm a.backward a.axis,dot_comm a.axis a.normal,dot_comm a.backward a.forward,
      dp,dq,vp,vq,b.dv,b.pq] <;> omega

namespace Gate
variable (g : f.Gate S R T N i)

abbrev base := g.face.base g.z g.axial

theorem position : f.pos i = g.base + g.face.normal := g.site

theorem offsets (h : f.Gate S R T N j) (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (edge : Along i j) :
    (h.face.normal = g.face.normal ∧
      (f.pos j = f.pos i + g.face.axis ∨ f.pos j = f.pos i - g.face.axis)) ∨
    (h.face.normal = -g.face.normal ∧ g.face.Offset (h.base-g.base)) := by
  rcases g.join h le room edge with ⟨n,s|s⟩|⟨n,c⟩
  · left
    exact ⟨n,.inl (by rw [s,g.site,Panel.outer,Panel.outer,Panel.base_axial]; abel)⟩
  · left
    exact ⟨n,.inr (by rw [s,g.site,Panel.outer,Panel.outer,Panel.base_prev]; abel)⟩
  · have o := g.face.offset c
    rw [h.position,g.position,n,neg_add_cancel_right,add_sub_cancel_right] at o
    exact .inr ⟨n,o⟩

end Gate
end FccHP.Fold
