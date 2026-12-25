module

public import CubicHP.TrackLastGap

/-! Select the ordinary plan on every block whose main anchor is
unavailable at the left boundary. From here on local evaluators
may assume the left end of the optimizer move is intact. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

theorem test_main : CanTest Job.Main := by
  intro U x w a z i t v o b l _
  have src := Opt.row_time i o (tableFor t v o).2.2
  have p := src.plan_time (tableFor t v o).1 (tableFor t v o).2.1
  have m := material_time i t v o b l
  have f := (issued_time src p m.owner).number Recipe.anchor
  exact (Num.lit _ 0).lt (l.add f)

theorem clipped_routes : ForRoutes (fun d => ¬d.Main) := by
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).localBoard.plain,?_,?_⟩
  · intro U x w i o b a z j m n p
    have y := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    exact y.plain p
  intro w o b a z j d h c
  exact h.clipped_paid c

structure Job.Core (d : Job) : Prop where
  known : d.Known 0
  main : d.Main
  other : d.op.code ≠ 120

theorem Job.Known.core {d : Job} {r : ℕ} (h : d.Known r)
    (m : d.Main) (e : d.op.code ≠ 120) : d.Core :=
  ⟨(h.primary m).1 ▸ h,m,e⟩

def CoreRoutes (A : Job → Prop) :=
  ∀ t v, ∃ F : Routes, RouteTime F ∧ ∀ w o b a z,
    let d := Job.mk w t v o b a z
    d.Core → A d → d.localBoard.Draw d.free (F w o b a z)

theorem CoreRoutes.other (u : CoreRoutes fun _ => True) : OtherRoutes := by
  have s : ForRoutes (fun d => d.Main ∧ d.op.code ≠ 120) := by
    intro t v
    obtain ⟨f,p,c⟩ := u t v
    refine ⟨f,p,?_⟩
    intro w o b a z r d h e
    exact c w o b a z (h.core e.1 e.2) trivial
  intro t v
  obtain ⟨F,p,c⟩ := ForRoutes.casesOn (P := Job.Main)
    (A := fun d => d.Main ∧ d.op.code ≠ 120) (B := fun d => ¬d.Main)
    test_main s clipped_routes t v
  refine ⟨F,p,?_⟩
  intro w o b a z r d h e
  apply c w o b a z r h
  split
  · exact ⟨by assumption,e⟩
  assumption

theorem CoreRoutes.partition {P A : Job → Prop} [DecidablePred P]
    (dec : CanTest P) (left : CoreRoutes P) (right : CoreRoutes fun d => A d ∧ ¬P d) :
    CoreRoutes A := by
  intro t v
  obtain ⟨f,s,h⟩ := left t v
  obtain ⟨g,r,k⟩ := right t v
  refine ⟨fun w o b a z => if P ⟨w,t,v,o,b,a,z⟩ then f w o b a z else g w o b a z,?_,?_⟩
  · intro U x w i o b a z j m n p
    simp only [ite_apply]
    exact (dec i t v o b m n).loc (s i o b m n p) (r i o b m n p)
  intro w o b a z d l u
  change d.localBoard.Draw d.free (if P d then _ else _)
  split <;> rename_i e
  · exact h w o b a z l e
  exact k w o b a z l ⟨u,e⟩

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem core_routes_suffice (a : CoreRoutes fun _ => True) : Target :=
  other_routes_suffice a.other

end
end CubicHP.Ratio
