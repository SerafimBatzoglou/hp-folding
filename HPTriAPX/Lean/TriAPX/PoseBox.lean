module
public import TriAPX.GateBand

/-! Horizontal port order and actual occupied regions of each
translated or half-turned disk, allowing either reading. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open DiskLabels.Catalog
variable {P : Dimensions} {C : P.D.Catalog} (Z : C.Placement) (x : C.Id) {z : Site}

theorem ports :
    (Z.path x (Z.up x)).start = ((Z.origin x).1-P.port,(Z.origin x).2) ∧
    (Z.path x (Z.up x)).finish = ((Z.origin x).1+P.port,(Z.origin x).2) := by
  change Z.move x ((Z.unit x).slide.facing (Z.up x)).start = _ ∧
    Z.move x ((Z.unit x).slide.facing (Z.up x)).finish = _
  cases h : Z.up x <;>
    simp only [Placement.move,h,Route.facing,ite_true,Bool.false_eq_true,ite_false,
      Route.reverse_start,Route.reverse_finish,(Z.unit x).slide_ends.1,(Z.unit x).slide_ends.2,
      Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,port,true_and] <;> omega

theorem box (rev : Bool) (m : (Z.path x rev).visits z) :
    |z.1-(Z.origin x).1| ≤ 2*C.radius x.1 x.2 ∧
    (if Z.up x then (Z.origin x).2 ≤ z.2 ∧ z.2 ≤ (Z.origin x).2+3*P.D.K+2*C.radius x.1 x.2
      else (Z.origin x).2-3*P.D.K-2*C.radius x.1 x.2 ≤ z.2 ∧ z.2 ≤ (Z.origin x).2) ∧
    (z.2 = (Z.origin x).2 → z = (Z.path x rev).start ∨ z = (Z.path x rev).finish) := by
  obtain ⟨u,v,e⟩ := (Z.visits x rev z).mp m
  have w : P.port ≤ 2*C.radius x.1 x.2 := by
    have := P.terminal
    have := C.large x.1 x.2
    omega
  have b : |u.1| ≤ 2*C.radius x.1 x.2 ∧ -3*P.D.K-2*C.radius x.1 x.2 ≤ u.2 ∧ u.2 ≤ 0 :=
    (Z.unit x).slide_box w v
  subst z
  refine ⟨?_,?_,?_⟩
  · rw [abs_le] at *
    unfold Placement.move
    split <;> simp only [Prod.fst_add,Prod.fst_sub] <;> omega
  · unfold Placement.move
    split_ifs <;> simp only [Prod.snd_add,Prod.snd_sub] <;> omega
  intro t
  have y : u.2 = 0 := by
    unfold Placement.move at t
    split at t <;> simp only [Prod.snd_add,Prod.snd_sub] at t <;> omega
  have o := ((Z.unit x).slide_clear v).2.2.mp y
  change Z.move x u = Z.move x ((Z.unit x).slide.facing rev).start ∨
    Z.move x u = Z.move x ((Z.unit x).slide.facing rev).finish
  cases rev
  · exact o.imp (congrArg _) (congrArg _)
  simp only [Route.facing,ite_true,Route.reverse_start,Route.reverse_finish]
  exact o.symm.imp (congrArg _) (congrArg _)

end TriAPX.Patch.Dimensions
