module
public import TriAPX.GuardMount

/-! Directed endpoints in third-frame coordinates. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (d : Fin 3)

theorem mountEnds (b : Bool) :
    (P.guardRow d b).start =
      P.mountAt d (if d = 1 then (row d P.frameScale b).finish else
        (row d P.frameScale b).start) ∧
    (P.guardRow d b).finish =
      P.mountAt d (if d = 1 then (row d P.frameScale b).start else
        (row d P.frameScale b).finish) := by
  let p := row d P.frameScale b
  let q := p.facing (decide (d = 1))
  have h : (P.guardRow d b).start = P.mountAt d q.start ∧
      (P.guardRow d b).finish = P.mountAt d q.finish := ⟨rfl,rfl⟩
  rw [h.1,h.2]
  by_cases e : d = 1 <;> simp [q,p,Route.facing,e,Route.reverse_start,Route.reverse_finish]

def rowX : ℤ := if d = 0 then P.R/2 else 0

theorem northEnds (h : d ≠ 1) :
    (P.guardRow d true).start = (P.rowX d,P.R+P.K) ∧
    (P.guardRow d true).finish = (P.rowX d+c d P.k,P.R+P.K) ∧
    (P.guardRow d false).start = (P.rowX d+c d P.k,P.R-1+P.K) ∧
    (P.guardRow d false).finish = (P.rowX d,P.R-1+P.K) := by
  obtain ⟨a,b,u,v⟩ := ends d P.frameScale
  rw [(P.mountEnds d true).1,(P.mountEnds d true).2,
    (P.mountEnds d false).1,(P.mountEnds d false).2]
  simp only [h,ite_false,a,b,u,v,mountAt,show P.frameScale.K = P.K from rfl,
    Prod.mk_add_mk,Prod.mk.injEq,rowX]
  omega

theorem southEnds :
    (P.guardRow 1 false).start = (0,-(P.R-1)-P.K) ∧
    (P.guardRow 1 false).finish = (-c 1 P.k,-(P.R-1)-P.K) ∧
    (P.guardRow 1 true).start = (-c 1 P.k,-P.R-P.K) ∧
    (P.guardRow 1 true).finish = (0,-P.R-P.K) := by
  obtain ⟨a,b,u,v⟩ := ends 1 P.frameScale
  rw [(P.mountEnds 1 true).1,(P.mountEnds 1 true).2,
    (P.mountEnds 1 false).1,(P.mountEnds 1 false).2]
  simp only [ite_true,a,b,u,v,mountAt,show P.frameScale.K = P.K from rfl,
    Prod.mk_sub_mk,Prod.mk.injEq,and_true]
  omega

end TriAPX.Patch.Dimensions
