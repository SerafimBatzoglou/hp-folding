module

public import CubicHP.DoubleSamples

/-! Keep the strip payments under its rigid motion. The endpoint
corner pays for the only vertical pair that can be covalent. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

structure Paid (f : Line) (H : ℕ → Prop) (h : ℕ) (u v : Clock) : Prop extends
    Strip f (u 0) (v (h+2)) where
  wins : Wins f (v (h+2)) (fun t => H t ∧ u 0 ≤ t) (3*h - fee h u v)

variable {e b d k h : ℕ} {f : Line} {H : ℕ → Prop} {u v : Clock}

theorem Strip.credit (a : Strip f e b) (s : Margins e b d) (dir m : Bool)
    (w : Wins f b (fun t => H t ∧ e ≤ t) k) :
    Wins (place dir m e b d f) b H k := by
  obtain ⟨E,l,y⟩ := w
  refine ⟨E,l,fun x hx => ?_⟩
  obtain ⟨ub,t,⟨p,c⟩,⟨q,g⟩,r⟩ := y x hx
  refine ⟨ub,t,p,q,?_⟩
  rw [a.middle s dir m c (by omega),a.middle s dir m g ub]
  exact embed_adj dir m r

theorem Paid.template (a : Paid f H h u v) (p : Prepared H d h u v) (dir m : Bool) :
    Template dir m true d H (3*h) (place dir m (u 0) (v (h+2)) d f) := by
  have w := a.credit p.room dir m a.wins
  have b := p.room.exit
  apply a.toStrip.template p.room
  unfold fee at w
  split at w
  · rename_i e
    rw [show 3*h = 3*h-1+1 by have := p.series.height; omega]
    apply w.late (i := 0) (j := d-1) (fun _ _ => rfl) (by omega) (by omega)
    refine ⟨by simp,by simp; omega,p.start,p.corner e,?_⟩
    simp only [place,join_left _ _ (Nat.zero_le _),enter_start,
      join_right _ _ (show v (h+2) < d-1 by omega),leave_corner _ b]
    decide
  exact w.extend (by omega) (fun _ _ => rfl)

abbrev Draw := ℕ → Clock → Clock → Line

def wrap (f : Draw) : Painter := fun dir m d h a b =>
  let u := front a
  let v := rear d h b
  place dir m (u 0) (v (h+2)) d (f h u v)

def Correct (f : Draw) := ∀ {H h u v}, Series H h u v → Paid (f h u v) H h u v

theorem Correct.wrap {f : Draw} (a : Correct f) : Works (Double.wrap f) := by
  intro dir m d h H x y l p
  have r := prepare p l
  exact (a r.series).template r dir m

end CubicHP.Ratio.Double
