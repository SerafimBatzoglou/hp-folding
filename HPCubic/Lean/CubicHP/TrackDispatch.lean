module

public import CubicHP.TrackPlainPaid

/-! Dispatch to a certified route by the optimizer tag. The proof and
the time bound use the actual input and the chosen cut. -/
@[expose] public section
namespace CubicHP.Ratio
open Cost Slide CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

def ForRoutes (P : Job → Prop) :=
  ∀ t v, ∃ F : Routes, RouteTime F ∧ ∀ w o b a z r,
    let d := Job.mk w t v o b a z
    d.Known r → P d → d.localBoard.Draw d.free (F w o b a z)

def CanTest (P : Job → Prop) :=
  ∀ {U : Type} {x : U → Bits} {w : U → Word} {a z : U → ℕ},
    Input x w → ∀ t v o b, Num x a → Num x z →
      Test x (fun u => P ⟨w u,t,v,o,b,a u,z u⟩)

theorem ForRoutes.casesOn {P A B : Job → Prop} [DecidablePred P]
    (dec : CanTest P) (left : ForRoutes A) (right : ForRoutes B) :
    ForRoutes (fun d => if P d then A d else B d) := by
  intro t v
  obtain ⟨f,s,h⟩ := left t v
  obtain ⟨g,r,k⟩ := right t v
  refine ⟨fun w o b a z => if P ⟨w,t,v,o,b,a,z⟩ then f w o b a z else g w o b a z,?_,?_⟩
  · intro U x w i o b a z j m n p
    simp only [ite_apply]
    exact (dec i t v o b m n).loc (s i o b m n p) (r i o b m n p)
  intro w o b a z j d l u
  change d.localBoard.Draw d.free (if P d then _ else _)
  split at u <;> rename_i e
  · rw [ite_eq_left e]
    exact h w o b a z j l u
  rw [ite_eq_right e]
  exact k w o b a z j l u

theorem test_code (code : ℕ) : CanTest (fun d => d.op.code = code) := by
  intro U x w a z i t v o b l _
  have src := Opt.row_time i o (tableFor t v o).2.2
  have p := src.plan_time (tableFor t v o).1 (tableFor t v o).2.1
  have m := material_time i t v o b l
  exact (issued_time src p m.owner).code.eq (Num.lit _ code)

theorem plain_routes : ForRoutes (fun d => d.op.code = 120) := by
  intro t v
  refine ⟨fun w o b a z => Weave.ladder (Job.mk w t v o b a z).localBoard.duration,?_,?_⟩
  · intro U x w i o b a z j m n p
    have y := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    exact (Access.atNum y.time y.width).ladder p
  intro w o b a z j d h c
  exact h.plain_paid c

def OtherRoutes := ForRoutes (fun d => d.op.code ≠ 120)

theorem OtherRoutes.all (a : OtherRoutes) : FragmentRoutes := by
  intro t v
  obtain ⟨F,u,e⟩ := ForRoutes.casesOn (P := fun d => d.op.code = 120)
    (A := fun d => d.op.code = 120) (B := fun d => d.op.code ≠ 120)
    (test_code 120) plain_routes a t v
  refine ⟨F,u,?_⟩
  intro w o b i j r d h
  apply e w o b i j r h
  split <;> assumption

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem other_routes_suffice (a : OtherRoutes) : Target :=
  fragments_suffice a.all

end
end CubicHP.Ratio
