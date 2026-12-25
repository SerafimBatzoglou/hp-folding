module

public import SquareHP.Star

/-! The boundary walk has degree at most two at every site. A site
    determines its time by injectivity, and its row by separation. -/
@[expose] public section
namespace SquareHP

namespace Fold
variable {w : Word} (f : Fold w) {x y : Site}

theorem rail_incident {p : ℕ → HPos w} {l h : ℕ}
    (link : f.linked p l h) (a : Adj x y) (m : seam x y ∈ f.railEdges p l h) :
    ∃ r, l ≤ r ∧ r ≤ h ∧ x = f.atTime (p r).val.val ∧
      Seam.Neighbor (fun i => f.pos (p i).val) l h r y := by
  obtain ⟨r,u,v,e,b⟩ := Seam.incident (v := fun i => f.pos (p i).val)
    (fun i d g => (f.mem_mates.mp
      (show (p (i+1)).val ∈ f.mates (p i).val from link i d g)).2.2) a m
  exact ⟨r,u,v,by rw [f.at_index,e],b⟩

theorem arc_incident {i j : HPos w} (a : Adj x y) (m : seam x y ∈ f.alongEdges i j) :
    ∃ t, betweenTimes i j t ∧ x = f.atTime t ∧
      Seam.Neighbor f.atTime (min i.val.val j.val.val) (max i.val.val j.val.val) t y := by
  obtain ⟨t,u,v,e,b⟩ := Seam.incident (v := f.atTime)
    (l := min i.val.val j.val.val) (h := max i.val.val j.val.val)
    (fun n _ b => f.step_time (by omega : n+1 < w.length)) a m
  exact ⟨t,⟨u,v⟩,e,b⟩

end Fold

namespace Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

def joints (r t : ℕ) := Seam.Star f.atTime (fun i => f.pos (C.p i).val)
  (fun i => f.pos (C.q i).val) C.l C.h r (C.p r).val.val (C.q r).val.val t

def Incident (x y : Site) := Adj x y ∧ seam x y ∈ C.contour

theorem parameters {x y : Site} (u : C.Incident x y) :
    ∃ r t, C.l ≤ r ∧ r ≤ C.h ∧ betweenTimes (C.p r) (C.q r) t ∧
      x = f.atTime t ∧ C.joints r t y := by
  obtain ⟨a,m⟩ := u
  have le : C.l ≤ C.h := by have := C.tall; omega
  simp only [contour,Finset.mem_union] at m
  rcases m with ((p|q)|w)|z
  · obtain ⟨t,h,e,b⟩ := f.arc_incident a p
    exact ⟨C.l,t,le_rfl,le,h,e,.inl ⟨.inl rfl,b⟩⟩
  · obtain ⟨r,u,v,e,b⟩ := f.rail_incident C.pair.second a q
    exact ⟨r,_,u,v,⟨min_le_right _ _,le_max_right _ _⟩,e,.inr (.inr ⟨rfl,b⟩)⟩
  · rw [Fold.alongEdges,min_comm,max_comm] at w
    obtain ⟨t,h,e,b⟩ := f.arc_incident (i := C.p C.h) (j := C.q C.h) a w
    exact ⟨C.h,t,le,le_rfl,h,e,.inl ⟨.inr rfl,b⟩⟩
  · obtain ⟨r,u,v,e,b⟩ := f.rail_incident C.pair.first a z
    exact ⟨r,_,u,v,⟨min_le_left _ _,le_max_left _ _⟩,e,.inr (.inl ⟨rfl,b⟩)⟩

theorem rim_degree {x y : Site} (u : C.Incident x y) : Seam.Two (C.Incident x) := by
  obtain ⟨r,t,a,b,c,d,_⟩ := C.parameters u
  have ne : (C.p r).val.val ≠ (C.q r).val.val := by
    intro e
    have q : C.p r = C.q r := Subtype.ext (Fin.ext e)
    exact (C.order r a b).ne (congrArg B.loc q)
  have bound : Seam.Two (C.joints r t) := Seam.star_two _ _ _ _ _ _ _ _ _ ne
  apply bound.sub
  intro z h
  obtain ⟨k,i,g,l,p,e,N⟩ := C.parameters h
  have eq : t = i := (f.time_unique (by unfold betweenTimes at c; omega)
    (by unfold betweenTimes at p; omega)).mp (d.symm.trans e)
  subst i
  have := C.separate r a b k g l t c p
  rwa [this] at N

end Rails.Size.Program.Cell
end SquareHP
