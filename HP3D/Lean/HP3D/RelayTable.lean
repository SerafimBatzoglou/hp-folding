module

public import HP3D.RelayPlan

/-! A finite check of the resource assignments for every pair of compatible roles. A donated token has a single destination. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

namespace Role
open Role

def extension : Role → List Token
  | start => full 0
  | finish => [((1,1),top)]
  | slideSingle => [((0,1),top)]
  | slideLong => [((0,1),top),(0,center)] ++ full (1,1)
  | _ => []

def move (r : Role) (t : Token) : Pos :=
  match r with
  | start | pass => if t = ((0,1),Tier.base) then (1,0) else 0
  | finish => if t.1 = 0 ∧ t.2 ≠ center then (0,-1) else 0
  | draw | slideSingle | slideLong =>
    if t = (0,center) ∨ t.1.1 = 1 then (1,0) else 0
  | _ => 0

def donor (r : Role) : List Role :=
  match r with
  | start => [start]
  | pass | finish | slideSingle | slideLong => [start,pass]
  | draw => [finish]
  | resumeSingle => [draw,slideSingle]
  | resumeLong => [slideLong]
  | keep => []

def origin : Role → Pos
  | start | keep => 0
  | draw => (0,1)
  | _ => (-1,0)

def supplies (r : Role) (d : Pos) (t : Token) :=
  ∃ u ∈ r.prior.stock ++ r.extension, offset d u = t ∧ d + r.move u = 0

instance (r : Role) (d : Pos) (t : Token) : Decidable (supplies r d t) := by
  unfold supplies
  infer_instance

theorem table (r : Role) : ∀ w ∈ r.donor, ∀ t ∈ r.output.stock,
    supplies r 0 t ∨ supplies w r.origin t := by
  cases r <;> decide +kernel

end Role

end Relay
end
end HP3D.Lower.Patch
