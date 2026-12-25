module

public import CubicHP.TrackHook

/-! The hook forces an additional contact below the ground corner.
Both optional outgoing contacts can still be counted. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

theorem Arc.drawTwo {s : Board} {d n : ℕ} {f : Line} {R : Site → Prop}
    (v : Arc f 0 n (0,0,0) (2,2,0) R) (h : s.OK) (free : Bool)
    (zone : ∀ i < n, Slab 2 free (f i)) (pin : f d = diag 1)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = n)
    (p : Wins f n s.H s.charge) : s.Draw free f := by
  constructor
  · rw [z]; exact v.run
  · rw [z,w]; exact zone
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=s.width by omega) with rfl|rfl|rfl
    · rw [h.first]; exact v.start
    · rw [m]; exact pin
    change f s.duration = _
    rw [z,w]; exact v.stop
  rw [z]; exact p

namespace Hooked
variable {u t d n : ℕ} (v : Hooked u t d n)
include v

theorem wins {H : ℕ → Prop} {k : ℕ} (x y : Bool)
    (a : H 0) (b : H u) (c : H d) (m : H t) (e : H (d+1))
    (g : x → H (d-1)) (h : y → H (n-1)) (r : k ≤ 3+x.toNat+y.toNat) :
    Wins (hookPath u t d n) n H k := by
  obtain ⟨o,f,i,j,l,s,w⟩ := v.sites
  have := v.base.first
  have := v.enter
  have := v.leave
  have := v.base.long
  have p := (Witnesses.empty (hookPath u t d n) n H).optional y
    (i := d) (j := n-1) (by omega) (by
      intro z
      apply hit_intro (by omega) (by omega) c (h z)
      rw [l,w]; decide)
  have q := p.prepend (i := u) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) b e
    rw [f,s]; decide)
  have v₁ := q.optional x (i := u) (j := d-1) (by omega) (by
    intro z
    apply hit_intro (by omega) (by omega) b (g z)
    rw [f,j]; decide)
  have v₂ := v₁.prepend (i := u) (j := t) (by omega) (by
    apply hit_intro (by omega) (by omega) b m
    rw [f,i]; decide)
  have v₃ := v₂.prepend (i := 0) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) a e
    rw [o,s]; decide)
  exact v₃.wins (by omega)

theorem draw {s : Board} (h : s.OK) (free : Bool)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = n)
    (p : Wins (hookPath u t d n) n s.H s.charge) : s.Draw free (hookPath u t d n) :=
  v.arc.drawTwo h free (fun _ => v.zone free) v.sites.2.2.2.2.1 w m z p

end Hooked
end CubicHP.Ratio.Slide.Board
