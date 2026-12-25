module
public import TriAPX.Separate

/-! Components separated in backbone order have disjoint filled disks.
The enclosure argument applies to both relative orders of the contacts. -/
@[expose] public section
namespace TriAPX.ContactPair
open Finset
variable {w : Word} {f : Fold w} (B D : ContactPair f) {s : ℕ}

def last := max B.a.2 B.b.2

theorem core : B.a.1 ∈ hs w ∧ B.last ∈ hs w := by
  obtain ⟨u,v,_⟩ := (f.mem_contacts (i := B.a.1) (j := B.a.2)).mp B.ha
  have t := ((f.mem_contacts (i := B.b.1) (j := B.b.2)).mp B.hb).2.1
  refine ⟨mem_hs.mpr u,?_⟩
  rcases le_total B.a.2 B.b.2 with l|l
  · rw [last,max_eq_right l]; exact mem_hs.mpr t
  rw [last,max_eq_left l]; exact mem_hs.mpr v

theorem interval : B.circuit.rim ⊆ (Icc B.a.1 B.last).image f.pos := by
  rw [B.rim_eq]
  apply image_mono
  intro j hj
  have := B.start
  have := B.overlap
  have := B.later
  simp only [pieces,last,mem_union,mem_Icc,min_le_iff,le_max_iff,Fin.le_def] at hj ⊢
  omega

theorem separate (tail : Tailed w s) (order : B.last < D.a.1) :
    Disjoint B.circuit.disk D.circuit.disk := by
  apply Circuit.disjoint_of_access
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (B.interval hz)
    exact f.outer_access tail D.core.1 D.core.2 D.interval
      (.inl (lt_of_le_of_lt (mem_Icc.mp hi).2 order))
  apply disjoint_left.mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (D.interval hz)
  exact f.outer_access tail B.core.1 B.core.2 B.interval
    (.inr (lt_of_lt_of_le order (mem_Icc.mp hi).1))

theorem alternating (tail : Tailed w s) (order : B.a.2.val < B.b.2.val) :
    B.middle.image f.pos ⊆ B.circuit.openSites :=
  B.open_part (f.two_pages tail B.ha B.hb ⟨B.start,B.overlap,order⟩)

theorem guarded (tail : Tailed w s) {c d : Edge w} (hc : c ∈ f.contacts)
    (hd : d ∈ f.contacts) (ca : Alternates Fin.val c B.a)
    (cd : Alternates Fin.val c d) (db : Alternates Fin.val d B.b) :
    B.middle.image f.pos ⊆ B.circuit.openSites :=
  B.open_part (f.three_links tail B.ha B.hb hc hd ca cd db)

end TriAPX.ContactPair
