module

public import SquareHP.TopSeries

/-! Assemble the entire top row, leaving the two exterior movements
    open. The only required prefix datum is a vector of lengths. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} {P : A.Assignment} {c : Costs} {R : Regions}

def topArea (P : A.Assignment) (p : Site) :=
  (∃ i ∈ A.objects, P.atVisit i p ∧
    (i = A.s.m → p.1 < P.colR i) ∧ (i = A.lastObj → P.colL i < p.1)) ∨
  (∃ i ∈ A.objects, i+1 ∈ A.objects ∧ P.shuttleZone i p)

def Inside (R : Regions) (W : Site → Prop) := ∀ r, r ≤ 4 → ∀ p, R r p → W p

namespace VisitList
variable (V : P.VisitList c)

theorem inside (u : withinSeries A.s.m A.lastObj V.C V.link R) :
    Inside R P.topArea := by
  intro r h p a
  rcases u r h p a with ⟨i,l,k,w⟩|⟨i,l,k,w⟩
  · have m := A.object_range.mpr ⟨l,k⟩
    have d := (V.paths i m).parts.inner r h p w
    exact .inl ⟨i,m,V.core_visit m r h p w,fun _ => d.2.2,fun _ => d.2.1⟩
  have m := A.object_range.mpr ⟨l,k.le⟩
  have n : i+1 ∈ A.objects := A.object_range.mpr ⟨by omega,k⟩
  rcases w with (w|w)|w
  · have d := (V.paths i m).parts.right r h p w
    exact .inl ⟨i,m,P.exit_visit m r h p w,fun _ => d.2.1,fun eq => (k.ne eq).elim⟩
  · exact .inr ⟨i,m,n,V.shuttles.room i m n r h p w⟩
  have d := (V.paths (i+1) n).parts.left r h p w
  exact .inl ⟨i+1,n,V.arrival_visit n r h p w,by intro; omega,fun _ => d.2.1⟩

theorem head_touch (u : withinSeries A.s.m A.lastObj V.C V.link R) :
    Touch (V.L A.s.m) R (P.startPort A.s.m) := by
  intro r h s k p a b
  have f := A.first_object
  rcases u s k p b with ⟨i,l,z,w⟩|⟨i,l,z,w⟩
  · have m := A.object_range.mpr ⟨l,z⟩
    rcases l.eq_or_lt with eq|lt
    · subst i
      exact (V.paths _ f).parts.first r h s k p a w
    exact (P.diff_visit f m lt.ne (V.arrival_visit f) (V.core_visit m) r h s k p a w).elim
  exact (V.left_link f (A.object_range.mpr ⟨l,z.le⟩) (A.object_range.mpr ⟨by omega,z⟩)
    (by omega) r h s k p a w).elim

theorem tail_touch (u : withinSeries A.s.m A.lastObj V.C V.link R) :
    Touch R (P.exitSites A.lastObj) (P.endPort A.lastObj) := by
  intro r h s k p a b
  have f := A.last_object
  rcases u r h p a with ⟨i,l,z,w⟩|⟨i,l,z,w⟩
  · have m := A.object_range.mpr ⟨l,z⟩
    rcases z.eq_or_lt with eq|lt
    · subst i
      exact (V.paths _ f).parts.last r h s k p w b
    exact (P.diff_visit m f lt.ne (V.core_visit m) (P.exit_visit f) r h s k p w b).elim
  exact (V.right_link f (A.object_range.mpr ⟨l,z.le⟩) (A.object_range.mpr ⟨by omega,z⟩)
    z.ne.symm s k r h p b w).elim

end VisitList
end SquareHP.Rails.Instance.Assignment
