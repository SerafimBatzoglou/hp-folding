module

public import CubicHP.TrackHigher

/-! Three or four contacts for the higher entrance. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board.Higher
open Weave

variable {t u d n : ℕ} (v : Higher t u d n)
include v

theorem sites :
    let f := higher t u d n
    f 0 = (0,0,0) ∧ f t = (0,1,-2) ∧ f u = (0,1,-1) ∧
    f d = (1,1,0) ∧ f (d+1) = (0,1,0) ∧ f (n-1) = (1,2,0) := by
  have := v.enter
  have := v.odd
  have := v.leave
  have := v.base.gap
  have := v.base.long
  have := v.base.middle
  have := v.base.endEven
  refine ⟨v.arc.start,?_,?_,?_,?_,?_⟩
  · rw [higher,Double.join_left _ _ (by omega),higherFront,via_left (by omega),
      higherStart,Double.join_left _ _ le_rfl,Double.join_right _ _ (by omega)]
    exact (arch_arc 0 0 0 1 (-2) (a := 2) (b := t) (by omega) (by omega) (by decide)).stop
  · rw [higher,Double.join_left _ _ (by omega),higherFront,via_left le_rfl]
    exact v.start.stop
  · rw [higher,Double.join_right _ _ (by omega)]
    exact (hook_exit_arc v.base.long (by omega)).start
  · rw [higher,Double.join_right _ _ (by omega)]
    exact hook_exit_next v.base.long (by omega)
  rw [higher,Double.join_right _ _ (by omega),hookExit,Double.join_right _ _ (by omega),
    Double.join_left _ _ le_rfl]

theorem wins {H : ℕ → Prop} {k : ℕ} (y : Bool)
    (a : H 0) (b : H u) (c : H d) (m : H t) (e : H (d+1))
    (h : y → H (n-1)) (r : k ≤ 3+y.toNat) : Wins (higher t u d n) n H k := by
  obtain ⟨o,f,i,j,l,s⟩ := v.sites
  have := v.enter
  have := v.leave
  have := v.base.gap
  have := v.base.long
  have p := (Witnesses.empty (higher t u d n) n H).optional y
    (i := d) (j := n-1) (by omega) (by
      intro z
      apply hit_intro (by omega) (by omega) c (h z)
      rw [j,s]; decide)
  have q := p.prepend (i := u) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) b e
    rw [i,l]; decide)
  have v₁ := q.prepend (i := t) (j := u) (by omega) (by
    apply hit_intro (by omega) (by omega) m b
    rw [f,i]; decide)
  have v₂ := v₁.prepend (i := 0) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) a e
    rw [o,l]; decide)
  exact v₂.wins (by omega)

theorem draw {s : Board} (h : s.OK) (free : Bool)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = n)
    (p : Wins (higher t u d n) n s.H s.charge) : s.Draw free (higher t u d n) :=
  v.arc.drawTwo h free (fun _ => Hooked.onFloorZone v.arc free) v.sites.2.2.2.1 w m z p

end CubicHP.Ratio.Slide.Board.Higher
