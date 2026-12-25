module
public import TriAPX.GuardEnds

/-! Bounding bands, including the one-sided endpoint constraints. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (d : Fin 3) {z : Site}

theorem northOuter (h : d ≠ 1) (m : (P.guardRow d true).visits z) :
    P.rowX d ≤ z.1 ∧ z.1 ≤ P.rowX d+c d P.k ∧
    P.R+P.K ≤ z.2 ∧ z.2 ≤ P.R+P.K+1 ∧ (z.1 = P.rowX d → z.2 = P.R+P.K) := by
  obtain ⟨⟨x,y⟩,g,rfl⟩ := P.guardCover d true m
  have u := sites d P.frameScale g
  simp only [show P.frameScale.K = P.K from rfl,ite_true,mountAt,h,ite_false,
    Prod.fst_add,Prod.snd_add,rowX] at u ⊢
  omega

theorem northInner (h : d ≠ 1) (m : (P.guardRow d false).visits z) :
    P.rowX d ≤ z.1 ∧ z.1 ≤ P.rowX d+c d P.k ∧
    P.R-2+P.K ≤ z.2 ∧ z.2 ≤ P.R-1+P.K ∧
    (z.1 = P.rowX d ∨ z.1 = P.rowX d+c d P.k → z.2 = P.R-1+P.K) := by
  obtain ⟨⟨x,y⟩,g,rfl⟩ := P.guardCover d false m
  have u := sites d P.frameScale g
  simp only [show P.frameScale.K = P.K from rfl,Bool.false_eq_true,ite_false,mountAt,h,
    Prod.fst_add,Prod.snd_add,rowX,true_implies] at u ⊢
  omega

theorem southInner (m : (P.guardRow 1 false).visits z) :
    -c 1 P.k ≤ z.1 ∧ z.1 ≤ 0 ∧
    -(P.R-1)-P.K ≤ z.2 ∧ z.2 ≤ -(P.R-1)-P.K+1 ∧
    (z.1 = -c 1 P.k ∨ z.1 = 0 → z.2 = -(P.R-1)-P.K) := by
  obtain ⟨⟨x,y⟩,g,rfl⟩ := P.guardCover 1 false m
  have u := sites 1 P.frameScale g
  simp only [show P.frameScale.K = P.K from rfl,Bool.false_eq_true,ite_false,mountAt,ite_true,
    Prod.fst_sub,Prod.snd_sub,true_implies] at u ⊢
  omega

theorem southOuter (m : (P.guardRow 1 true).visits z) :
    -c 1 P.k ≤ z.1 ∧ z.1 ≤ 0 ∧
    -P.R-P.K-1 ≤ z.2 ∧ z.2 ≤ -P.R-P.K ∧ (z.1 = 0 → z.2 = -P.R-P.K) := by
  obtain ⟨⟨x,y⟩,g,rfl⟩ := P.guardCover 1 true m
  have u := sites 1 P.frameScale g
  simp only [show P.frameScale.K = P.K from rfl,ite_true,mountAt,
    Prod.fst_sub,Prod.snd_sub] at u ⊢
  omega

end TriAPX.Patch.Dimensions
