module
public import TriAPX.Corner

/-! Transfer the two-neighbor capacity of actual P letters to a
local closure property of retained H sites. -/
@[expose] public section
namespace TriAPX
open Finset
variable {P : Ports} {X : Finset Site} {x z : Site} {w : Word}

theorem External.force (p : External P X) (hx : x ∈ X) (d : (link X x).card = 4)
    (adj : Adj x z) (out : z ∉ X) : z ∈ P x := by
  have eq : P x = around x \ X := by
    apply eq_of_subset_of_card_le (p.outside x hx)
    have ss : (link X x).image (x+·) ⊆ around x ∩ X := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image.mpr ⟨a,(mem_link.mp ha).1,rfl⟩,(mem_link.mp ha).2⟩
    have h := card_le_card ss
    rw [card_image_of_injective _ (add_right_injective x),d] at h
    have := card_sdiff_add_card_inter (around x) X
    have := around_card x
    have := p.count x hx
    omega
  rw [eq]
  exact mem_sdiff.mpr ⟨mem_around.mpr adj,out⟩

def TwoUsers (P : Ports) (X : Finset Site) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ v ∈ P x, v ∈ P y → v ∈ P z →
    x = y ∨ x = z ∨ y = z

theorem Fold.twoUsers (f : Fold w) (cap : Isolated w) (s : X ⊆ f.black) :
    TwoUsers f.ports X := by
  intro x hx y hy z hz v vx vy vz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (s hx)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (s hy)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (s hz)
  simp only [f.ports_eq hi,f.ports_eq hj,f.ports_eq hk,mem_insert,mem_singleton] at vx vy vz
  rcases vx with rfl|rfl <;>
    simp only [f.avoid.eq_iff,Fin.ext_iff] at vy vz ⊢ <;>
    have := cap.prev_eq hi <;> have := cap.prev_eq hj <;> have := cap.prev_eq hk <;>
    have := cap.next_eq hi <;> have := cap.next_eq hj <;> have := cap.next_eq hk <;> omega

theorem Sharp.diamond (s : Sharp X) (p : External P X) (two : TwoUsers P X) :
    Diamond X := by
  intro x hx a ha b hb hd pa pb
  by_contra hole
  have z : Adj x (x+(a+b)) := by simpa only [Adj,add_sub_cancel_left] using hd
  have za : Adj (x+a) (x+(a+b)) := by
    simpa only [Adj,← add_assoc,add_sub_cancel_left] using hb
  have zb : Adj (x+b) (x+(a+b)) := by
    rw [add_comm a b]
    simpa only [Adj,← add_assoc,add_sub_cancel_left] using ha
  have da := s.tip hx ha hb hd pa pb hole
  have db := s.tip hx hb ha (by rwa [add_comm]) pb pa (by rwa [add_comm b a])
  have dx := s.base hx ha hb hd pa pb hole
  have hit := two _ hx _ pa _ pb _ (p.force hx dx z hole)
    (p.force pa da za hole) (p.force pb db zb hole)
  rcases hit with h|h|h
  · exact (show Adj x (x+a) by simpa only [Adj,add_sub_cancel_left] using ha).ne h
  · exact (show Adj x (x+b) by simpa only [Adj,add_sub_cancel_left] using hb).ne h
  have e := add_left_cancel h
  have impossible : ∀ v ∈ dirs, v+v ∉ dirs := by decide +kernel
  exact impossible a ha (by rwa [← e] at hd)

theorem Fold.diamond (f : Fold w) (cap : Isolated w) (c : Clean f.ports f.black X) :
    Diamond X :=
  (c.sharp (f.external cap)).diamond ((f.external cap).subset c.sub) (f.twoUsers cap c.sub)

end TriAPX
