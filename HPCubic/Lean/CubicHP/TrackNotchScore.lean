module

public import CubicHP.TrackNotch

/-! Five contacts for either orientation. A long edge with the
required H beside it pays two more. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {u c d : ℕ}

theorem Notch.wins {H : ℕ → Prop} {k : ℕ} (v : Notch u c d) (early strong : Bool)
    (a : H 0) (b : H u) (p : H (u+1)) (q : H (u+2))
    (r : H c) (y : H d) (z : H (d+1))
    (l : early = false ∨ strong = true → H (u+3))
    (g : early = true ∨ strong = true → H (d-1))
    (x : early → strong → u+6 ≤ c) (m : early = false → strong → c+4 ≤ d)
    (w : k ≤ 5+2*strong.toNat) : Wins (notch u c d) (d+2) H k := by
  obtain ⟨o,i,j,f,s,t,e,h,n⟩ := v.sites
  have := v.room
  have := v.gap
  have := v.tail
  have a₁ := (Witnesses.empty (notch u c d) (d+2) H).prepend (i := c) (j := d+1)
    (by omega) (by
      apply hit_intro (by omega) (by omega) r z
      rw [t,n]; decide)
  have a₂ := a₁.optional (!early && strong) (i := c) (j := d-1) (by omega) (by
    intro k
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
    have := m k.1 k.2
    apply hit_intro (by omega) (by omega) r (g (.inr k.2))
    rw [t,e]; decide)
  have a₃ := a₂.optional (early && strong) (i := u+3) (j := c) (by omega) (by
    intro k
    simp only [Bool.and_eq_true] at k
    have := x k.1 k.2
    apply hit_intro (by omega) (by omega) (l (.inr k.2)) r
    rw [s,t]; decide)
  have a₄ := a₃.prepend (i := u+2) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) q z
    rw [f,n]; decide)
  have a₅ := a₄.prepend (i := u+1) (j := d) (by omega) (by
    apply hit_intro (by omega) (by omega) p y
    rw [j,h]; decide)
  have a₆ := a₅.optional (early || strong) (i := u) (j := d-1) (by omega) (by
    intro k
    apply hit_intro (by omega) (by omega) b (g (Bool.or_eq_true_iff.mp k))
    rw [i,e]; decide)
  have a₇ := a₆.optional (!early || strong) (i := u) (j := u+3) (by omega) (by
    intro k
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at k
    apply hit_intro (by omega) (by omega) b (l k)
    rw [i,s]; decide)
  have a₈ := a₇.prepend (i := 0) (j := u+1) (by omega) (by
    apply hit_intro (by omega) (by omega) a p
    rw [o,j]; decide)
  apply a₈.wins
  cases early <;> cases strong <;> simp at w ⊢ <;> omega

theorem Notch.draw {s : Board} (v : Notch u c d) (h : s.OK) (free : Bool)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = d+2)
    (p : Wins (notch u c d) (d+2) s.H s.charge) : s.Draw free (notch u c d) := by
  constructor
  · rw [z]; exact v.arc.run
  · rw [z,w]; exact fun _ => v.zone free
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=s.width by omega) with rfl|rfl|rfl
    · rw [h.first]; exact v.arc.start
    · rw [m]; exact v.sites.2.2.2.2.2.2.2.1
    change notch _ _ _ s.duration = _
    rw [z,w]; exact v.arc.stop
  rw [z]; exact p

end CubicHP.Ratio.Slide.Board
