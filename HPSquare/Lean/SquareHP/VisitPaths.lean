module

public import SquareHP.PaidVisit

/-! The three bundles in a visit column at the paid lengths, with
    all intersection conditions needed to read the original word. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i : ℕ}

def coreSites (i : ℕ) (D : Regions) :=
  mergeSites (P.numbered i) (mergeSites D (P.topSites i))

structure VisitPaths (i : ℕ) (c n : Costs) (L D : Regions) : Prop where
  enter : Bundle (westPort (P.colR i) (A.homeY i))
    (southPort (P.visitR i) (96*A.s.unitZ)) n L
  paid : ∀ r, r ≤ 4 → c r+n r = A.s.J.toNat
  second : Bundle (southPort (P.visitR i) (96*A.s.unitZ-A.markDrop))
    (westPort (P.portE i) (P.level i)) (A.charge i (P.label i)) D
  leave : Bundle (westPort (P.portW i) (P.level i)) (westPort (P.colL i) (A.homeY i))
    (fun _ => (P.visitBox i).outCost) (P.visitBox i).outbound
  parts : (P.visitBox i).Parts L (P.coreSites i D) (P.visitBox i).outbound
  numbers : Touch (P.numbered i) (mergeSites D (P.topSites i))
    (southPort (P.visitR i) (96*A.s.unitZ-A.markDrop))
  body : Touch D (P.topSites i) (westPort (P.portE i) (P.level i))

theorem visit_paths (m : i ∈ A.objects) {c : Costs} (h : A.Small c 8000) :
    ∃ n L D, P.VisitPaths i c n L D := by
  obtain ⟨a,S,f,u⟩ := P.arrival_fan m h
  obtain ⟨b,T,g,k⟩ := P.entry_fan m
  have v := P.visit_valid m
  have j := P.visit_marks m
  have d := P.visit_mounted m
  exact ⟨_,_,_,v.inbound f,u,(v.approach g).recost k,v.outbound,
    v.parts f g j d,v.mark_tail j g d,v.entry_body g d⟩

theorem next_paths (m : i ∈ A.objects) (w : i+1 ∈ A.objects) :
    ∃ n L D, P.VisitPaths (i+1) (P.prefixCost i) n L D :=
  P.visit_paths w (P.prefix_small m w)

end SquareHP.Rails.Instance.Assignment
