module

public import SquareHP.Guards
public import SquareHP.Line

/-! Each counted component has a single path of full sites visiting all
    ten B arms, with no repeated arm. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open SimpleGraph
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

noncomputable abbrev arm (i : HPos B.schedule.tape.word) := B.arms.label i.val

structure SectionPath {w : Word} (g : Fold w) (aOf : HPos w → Fin 21) (c : g.graph.ConnectedComponent) where
  first : HPos w
  last : HPos w
  walk : g.graph.Walk first last
  simple : walk.IsPath
  support : ∀ z, z ∈ walk.support ↔ g.Full z ∧ g.graph.connectedComponentMk z = c
  covers : ∀ a ∈ bArms, a ∈ walk.support.map aOf

abbrev Strand (c : f.graph.ConnectedComponent) := SectionPath f B.arm c

theorem strand_exists {c : f.graph.ConnectedComponent} (h : c ∈ B.spanning f) :
    Nonempty (B.Strand f c) := by
  obtain ⟨x,⟨dx,_,cx⟩,_⟩ := B.visit_exists f h 11 (by decide)
  obtain ⟨i,j,p,hp,_,_,all⟩ :=
    f.full_path B.schedule.tape.capped c ⟨x,dx,cx⟩
  refine ⟨⟨i,j,p,hp,all,?_⟩⟩
  intro a ha
  obtain ⟨z,⟨dz,e,cz⟩,_⟩ := B.visit_exists f h a (Finset.mem_filter.mp ha).2
  exact List.mem_map.mpr ⟨z,(all _).mpr ⟨dz,cz⟩,e⟩

namespace Strand
variable {B f} {c : f.graph.ConnectedComponent} (C : B.Strand f c)

theorem full {i} (h : i ∈ C.walk.support) : f.Full i := ((C.support i).mp h).1

theorem distinct : (C.walk.support.map B.arm).Nodup := by
  apply List.Nodup.map_on _ C.simple.support_nodup
  intro i hi j hj eq
  obtain ⟨di,ci⟩ := (C.support i).mp hi
  obtain ⟨dj,cj⟩ := (C.support j).mp hj
  exact B.only_visit f di dj eq (ci.trans cj.symm)

theorem upper : C.walk.length ≤ 20 := by
  have h : (C.walk.support.map B.arm).toFinset.card ≤ 21 := by
    simpa using Finset.card_le_univ (C.walk.support.map B.arm).toFinset
  rw [List.toFinset_card_of_nodup C.distinct,List.length_map,Walk.length_support] at h
  omega

theorem disjoint {d : f.graph.ConnectedComponent} (D : B.Strand f d) (ne : c ≠ d) :
    C.walk.support.Disjoint D.walk.support := by
  intro i hi hj
  exact ne (((C.support i).mp hi).2.symm.trans ((D.support i).mp hj).2)

end Strand
end SquareHP.Rails.Size.Program
