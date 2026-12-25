module
public import TriAPX.ReleaseFlip

/-! A thin path replaces a displaced occurrence at the very same ports
and on the very same clock, for all orientations and reading directions. -/
@[expose] public section
namespace TriAPX.DiskLabels.Catalog.Placement
variable {D : DiskLabels} {C : Catalog D} (Z : Placement C) (x : C.Id)
  {H : ℤ} (h : 4 ≤ H) (small : H ≤ C.radius x.1 x.2) (even : H%2 = 0)
local notation "e₀" => 25*Slots.spanBudget 1 D.spacing

def thin : Thin.Fit e₀ H (Thin.width (C.radius x.1 x.2) H) (Z.unit x).slide.len := by
  have u : (Z.unit x).S.K = D.K := (Z.unit x).scale
  have v : (Z.unit x).S.R = (C.radius x.1 x.2) := D.unit_radius x.1 x.2.val (Z.left x) (Z.right x)
  have := C.large x.1 x.2
  have := D.scales
  have m := Thin.disk (Z.unit x) (by omega) h (small.trans_eq v.symm) even
  rw [v] at m
  exact m

variable (rev : Bool)

def replacement :=
  ((Z.thin x h small even).down.facing rev).placed (Z.move x) (Z.unique x) (Z.step x)

-- Reverse and move two abstract routes before using the concrete disks.
private theorem moveEnds (X Y : Route) (r : Bool) (f : Site → Site)
    (inj : Function.Injective f) (step : ∀ p q, Adj p q → Adj (f p) (f q))
    {a b : Site} {n : ℤ}
    (hx : X.start = a ∧ X.finish = b ∧ X.len = Y.len)
    (hy : Y.start = a ∧ Y.finish = b)
    (len : ((Y.facing r).placed f inj step).len = n) :
    let U := (X.facing r).placed f inj step
    let V := (Y.facing r).placed f inj step
    U.start = V.start ∧ U.finish = V.finish ∧ U.len = n := by
  have s := hx.1.trans hy.1.symm
  have t := hx.2.1.trans hy.2.symm
  change f (X.facing r).start = f (Y.facing r).start ∧
    f (X.facing r).finish = f (Y.facing r).finish ∧ (X.facing r).len = n
  cases r
  · exact ⟨congrArg _ s,congrArg _ t,hx.2.2.trans len⟩
  simp only [Route.facing,ite_true,Route.reverse_start,Route.reverse_finish,s,t,true_and]
  exact hx.2.2.trans len

theorem replace_ends :
    (Z.replacement x h small even rev).start = (Z.path x rev).start ∧
    (Z.replacement x h small even rev).finish = (Z.path x rev).finish ∧
    (Z.replacement x h small even rev).len = (C.text x).s := by
  exact moveEnds (Z.thin x h small even).down (Z.unit x).slide rev (Z.move x)
    (Z.unique x) (Z.step x) (Z.thin x h small even).same (Z.unit x).slide_ends (Z.length x rev)

theorem replace_sites {z : Site} (m : (Z.replacement x h small even rev).visits z) :
    |z.1-(Z.origin x).1| ≤ e₀ + Thin.width (C.radius x.1 x.2) H ∧
    (if Z.up x then (Z.origin x).2 ≤ z.2 ∧ z.2 ≤ (Z.origin x).2+H
     else (Z.origin x).2-H ≤ z.2 ∧ z.2 ≤ (Z.origin x).2) ∧
    (z.2 = (Z.origin x).2 → z = (Z.path x rev).start ∨ z = (Z.path x rev).finish) := by
  let F := Z.thin x h small even
  obtain ⟨i,l,r,q⟩ := m
  let u := (F.down.facing rev).atTime i
  have t : (F.down.facing rev).visits u := ⟨i,l,r,rfl⟩
  have y : F.down.visits u := by
    unfold Route.facing at t
    split at t
    · exact (F.down.reverse_visits _).mp t
    exact t
  have v := F.below y
  have p : 1 ≤ Thin.width (C.radius x.1 x.2) H := by
    have := sq_nonneg (C.radius x.1 x.2)
    unfold Thin.width
    have := Int.ediv_nonneg (show 0 ≤ 4*(C.radius x.1 x.2)^2+H-1 by omega)
      (show 0 ≤ H by omega)
    omega
  change Z.move x u = z at q
  subst z
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    unfold move
    split <;> simp only [Prod.fst_sub,Prod.fst_add] <;> omega
  · unfold move
    split <;> simp only [Prod.snd_sub,Prod.snd_add] <;> omega
  intro s
  have k : u.2 = 0 := by
    unfold move at s
    split at s <;> simp only [Prod.snd_sub,Prod.snd_add] at s <;> omega
  have o : u = (Z.unit x).slide.start ∨ u = (Z.unit x).slide.finish := by
    rw [(Z.unit x).slide_ends.1,(Z.unit x).slide_ends.2]
    exact (v.2.2.2.2 k).imp (fun m => Prod.ext m k) (fun m => Prod.ext m k)
  change _ = Z.move x ((Z.unit x).slide.facing rev).start ∨
    _ = Z.move x ((Z.unit x).slide.facing rev).finish
  cases rev
  · exact o.imp (congrArg _) (congrArg _)
  simp only [Route.facing,ite_true,Route.reverse_start,Route.reverse_finish]
  exact o.symm.imp (congrArg _) (congrArg _)

end TriAPX.DiskLabels.Catalog.Placement
