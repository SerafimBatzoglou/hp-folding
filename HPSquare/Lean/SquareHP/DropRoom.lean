module

public import SquareHP.DropBends

/-! Common support bounds for the final descent. The parameter b
    is the current eastern endpoint, before or after the plain run. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {r : ℕ} {p : Site}

def rightZone (b : ℤ) (r : ℕ) (p : Site) :=
  A.gateR ≤ p.1 ∧ p.1 ≤ b ∧ 0 < p.2 ∧ p.2 < 100*A.s.unitZ ∧
    (p.1 ≤ A.turnR+2 → A.lastY-2 ≤ p.2) ∧ (p.1 = b → p = eastPort b A.portY r)

theorem drop_limits :
    A.gateR < A.dropX-A.s.lambdaZ/16 ∧
    A.turnR+2 < A.dropX-A.s.lambdaZ/16 ∧
    A.dropX+A.s.lambdaZ/16 < A.mobileW-3422 ∧ 0 < A.s.lambdaZ/16 :=
  ⟨A.drop_space.2.1,A.descent_space.2.1,A.descent_space.2.2.1,by have := A.end_scale; omega⟩

theorem high_zone (i : r ≤ 4) (a : A.highZone r p) : A.rightZone (A.mobileW-3422) r p := by
  have l := A.drop_limits
  have h := A.last_height.2.1
  have z := A.end_scale.1
  have lo : A.dropY ≤ p.2 := a.1.elim (fun e => e.le) (fun e => (congrArg Prod.snd e).ge)
  have y : 0 < A.dropY := by unfold dropY; omega
  refine ⟨a.2.1,a.2.2.1.trans l.2.2.1.le,y.trans_le lo,a.2.2.2.1.trans_lt h,?_,?_⟩
  · intro u
    rw [a.2.2.2.2 (u.trans_lt l.2.1)]
    omega
  exact fun e => ((a.2.2.1.trans_lt l.2.2.1).ne e).elim

theorem marks_zone (a : A.dropX-A.s.slack < p.1 ∧ p.1 < A.dropX+A.s.slack ∧
    A.dropY-A.markDrop ≤ p.2 ∧ p.2 ≤ A.dropY) (r : ℕ) :
    A.rightZone (A.mobileW-3422) r p := by
  have := A.drop_limits
  have := A.short_drop
  have := A.end_scale
  unfold dropY at a
  unfold rightZone
  omega

theorem low_zone (a : A.lowZone r p) : A.rightZone (A.mobileW-3422) r p := by
  have l := A.drop_limits
  have z := A.end_scale.1
  have b : A.portY-2 > 0 := by unfold portY; omega
  have t : A.dropY-A.markDrop < 100*A.s.unitZ := by
    have := A.short_drop
    unfold dropY
    omega
  have u : p.2 ≤ A.dropY-A.markDrop :=
    a.1.elim (fun e => e.le) (fun e => (congrArg Prod.snd e).le)
  exact ⟨l.1.le.trans a.2.1,a.2.2.1,b.trans_le a.2.2.2.1,u.trans_lt t,
    fun x => (l.2.1.not_ge (a.2.1.trans x)).elim,
    fun e => Prod.ext e (a.2.2.2.2 (l.2.2.1.trans_eq e.symm))⟩

theorem tail_zone (i : r ≤ 4) (a : eastLine (A.mobileW-3422) A.mobileW A.portY r p) :
    A.rightZone A.mobileW r p := by
  have := A.drop_limits
  have := A.end_scale.1
  have g : A.gateR ≤ A.mobileW-3422 := by omega
  have t : A.turnR+2 < A.mobileW-3422 := by omega
  refine ⟨g.trans a.2.1,a.2.2,?_,?_,fun u => (t.not_ge (a.2.1.trans u)).elim,
    fun e => Prod.ext e a.1⟩
  all_goals unfold eastLine horiz portY at a; omega

end SquareHP.Rails.Instance
