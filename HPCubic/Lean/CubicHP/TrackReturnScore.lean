module

public import CubicHP.TrackReturn

/-! Two mandatory contacts at the return corner, with one more
on either side when the corresponding outgoing H is present. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {u d n : ℕ}

theorem Returning.wins {H : ℕ → Prop} {k : ℕ} (v : Returning u d n) (x y : Bool)
    (a : H 0) (b : H u) (c : H d) (e : H (d+1))
    (g : x → u+4 ≤ d ∧ H (d-1)) (h : y → H (n-1))
    (r : k ≤ 2+x.toNat+y.toNat) : Wins (returning u d n) n H k := by
  have o : returning u d n 0 = (0,0,0) := v.arc.start
  have := v.first
  have := v.gap
  have := v.long
  have p := (Witnesses.empty (returning u d n) n H).optional y
    (i := d) (j := n-1) (by omega) (by
      intro m
      apply hit_intro (by omega) (by omega) c (h m)
      rw [v.mid,v.late]; decide)
  have q := p.prepend (i := u) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) b e
    rw [v.low,v.after]; decide)
  have t := q.optional x (i := u) (j := d-1) (by omega) (by
    intro m
    obtain ⟨j,z⟩ := g m
    apply hit_intro (by omega) (by omega) b z
    rw [v.low,v.before]; decide)
  have s := t.prepend (i := 0) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) a e
    rw [o,v.after]; decide)
  exact s.wins (by omega)

theorem Returning.draw {s : Board} (v : Returning u d n) (h : s.OK) (free : Bool)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = n)
    (p : Wins (returning u d n) n s.H s.charge) : s.Draw free (returning u d n) := by
  constructor
  · rw [z]; exact v.arc.run
  · rw [z,w]; exact fun _ => v.zone free
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=s.width by omega) with rfl|rfl|rfl
    · rw [h.first]; exact v.arc.start
    · rw [m]; exact v.mid
    change returning _ _ _ s.duration = _
    rw [z,w]; exact v.arc.stop
  rw [z]; exact p

end CubicHP.Ratio.Slide.Board
