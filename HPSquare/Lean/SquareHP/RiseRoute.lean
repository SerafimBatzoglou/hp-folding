module

public import SquareHP.RiseCosts

/-! Two adjustments and four marks on the initial rise. Bound all
    occupied sites after turning back into physical coordinates. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def riseZone (r : ℕ) (p : Site) :=
  3422 ≤ p.1 ∧ p.1 ≤ A.trainW ∧ A.portY-2 ≤ p.2 ∧ p.2 ≤ A.s.frameY+2 ∧
    (p.1 = 3422 → p = eastPort 3422 A.portY r) ∧
    (A.gateL ≤ p.1 → p.2 = A.s.frameY+((r:ℤ)-2))

theorem rise_route (E : Finset ℕ) :
    ∃ S, Spelled (A.plan.timer 10) E (A.outerBefore 0) A.trainStart
      (eastPort 3422 A.portY) (eastPort A.trainW A.s.frameY) S ∧
    ∀ r, r ≤ 4 → ∀ p, S r p → A.riseZone r p := by
  obtain ⟨⟨n,S,u,e⟩,⟨m,T,v,f⟩⟩ := A.rise_fans
  obtain ⟨z,d,s,g⟩ := A.end_scale
  have a := A.levels_room
  have b := A.short_drop
  have l : -A.turnL + A.s.lambdaZ/16 < -3422 := by unfold turnL; omega
  have k : -A.trainW < -A.turnL - A.s.lambdaZ/16 := by unfold trainW turnL; omega
  have p : -(28*A.s.unitZ)+4 < -A.portY := by unfold portY; omega
  have q : -A.riseY < -(29*A.s.unitZ) := by unfold riseY; omega
  have h : -(39*A.s.unitZ) < -A.riseY-A.markDrop := by unfold riseY; omega
  have w : -A.s.frameY+4 < -(40*A.s.unitZ) := by omega
  have left := u.arrival_bundle (show -A.turnL+4 < -3422 by unfold turnL; omega) p
    (by omega) q
  have right := v.entry_bundle (show -A.trainW+4 < -A.turnL by unfold trainW turnL; omega)
    h (by omega) w
  have L := fun r (i : r ≤ 4) (o : Site) => u.arrival_bounds (p := o) i l p (by omega) q d
  have R := fun r (i : r ≤ 4) (o : Site) => v.entry_bounds (p := o) i k h (by omega) w d
  obtain ⟨M,t,box⟩ := A.outer_join (j := 0) (.inl rfl) E (left.recost e) (right.recost f)
    (fun r i _ a => (L r i _ a).1) (fun r i _ a => (R r i _ a).1) (west_rack _ _) (west_rack _ _)
  refine ⟨_,t.half,?_⟩
  rintro r i _ ⟨o,c,rfl⟩
  simp only [riseZone,halfTurn,eastPort,Prod.ext_iff]
  rcases c with (c|c)|c
  · have t := L r i o c
    simp only [southPort,Prod.ext_iff,turnL,riseY,portY] at t
    unfold trainW gateL portY
    omega
  · have t := box r i o c
    unfold turnL riseY at t
    unfold trainW gateL portY
    omega
  have t := R r i o c
  simp only [southPort,Prod.ext_iff,turnL,riseY] at t
  unfold gateL portY
  omega

end SquareHP.Rails.Instance
