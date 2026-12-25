module

public import CubicHP.TrackDirect

/-! Two mandatory pairs and four options. The last H can touch
two pins, but only once the intermediate H is sufficiently far away. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board.Direct
open Weave

variable {u d t n : ℕ} (v : Direct u d t n)
include v

theorem wins {H : ℕ → Prop} {k : ℕ} (first middle last extra : Bool)
    (a : H 0) (b : H u) (c : H d) (e : H (d+1)) (p : d+3 ≤ t)
    (l : first → 4 ≤ u ∧ H 1) (m : middle → t+3 ≤ n ∧ H t) (r : last → H (n-1))
    (z : extra → d+6 ≤ n ∧ H (d+2) ∧ H (n-1))
    (w : k ≤ 2+first.toNat+middle.toNat+last.toNat+extra.toNat) :
    Wins (directPath u d t n) n H k := by
  obtain ⟨o,i,j,f,s,y,g,h⟩ := v.sites
  have := v.first
  have := v.pin
  have := v.long
  have a₁ := (Witnesses.empty (directPath u d t n) n H).optional extra
    (i := d+2) (j := n-1) (by omega) (by
      intro q
      obtain ⟨_,k₁,k₂⟩ := z q
      apply hit_intro (by omega) (by omega) k₁ k₂
      rw [y,g]; decide)
  have a₂ := a₁.optional last (i := d) (j := n-1) (by omega) (by
    intro q
    apply hit_intro (by omega) (by omega) c (r q)
    rw [f,g]; decide)
  have a₃ := a₂.optional middle (i := u) (j := t) (by omega) (by
    intro q
    obtain ⟨x,k⟩ := m q
    apply hit_intro (by omega) (by omega) b k
    rw [j,h p x]; decide)
  have a₄ := a₃.prepend (i := u) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) b e
    rw [j,s]; decide)
  have a₅ := a₄.optional first (i := 1) (j := u) (by omega) (by
    intro q
    obtain ⟨_,k⟩ := l q
    apply hit_intro (by omega) (by omega) k b
    rw [i,j]; decide)
  have a₆ := a₅.prepend (i := 0) (j := d+1) (by omega) (by
    apply hit_intro (by omega) (by omega) a e
    rw [o,s]; decide)
  exact a₆.wins (by omega)

theorem draw {s : Board} (h : s.OK) (free : Bool)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = n)
    (p : Wins (directPath u d t n) n s.H s.charge) : s.Draw free (directPath u d t n) := by
  constructor
  · rw [z]; exact v.arc.run
  · rw [z,w]; exact fun _ => v.zone free
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=s.width by omega) with rfl|rfl|rfl
    · rw [h.first]; exact v.arc.start
    · rw [m]; exact v.sites.2.2.2.1
    change directPath _ _ _ _ s.duration = _
    rw [z,w]; exact v.arc.stop
  rw [z]; exact p

end CubicHP.Ratio.Slide.Board.Direct
