module

public import FccHP.PacketPhase

/-! Specialization to the packet and neighborhood sizes in SEVEN
and REDUCTION, independent of the compiler's seed bounds. -/
@[expose] public section
namespace FccHP
namespace Alphabet

def radius (b : ℕ) := 10^8 * period b * cap b

theorem packet_scale {b R : ℕ} (pos : 0 < b) (big : 10^12*radius b ≤ R) :
    10^8*cap b ≤ R ∧ 16*cap b ≤ 2*radius b ∧
    radius b+7*cap b+6 ≤ R/4 ∧
    radius b+20*cap b+3*cap b*(108*b) ≤ 2*radius b := by
  have lo : cap b ≤ period b * cap b :=
    Nat.le_mul_of_pos_left _ (by unfold period; omega)
  have hi : 3*cap b*(108*b) ≤ 3*(period b * cap b) := by
    rw [show 3*cap b*(108*b) = 3*((108*b)*cap b) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold period; omega))
  have nonzero : 0 < cap b := by unfold cap base; omega
  have e : radius b = 100000000*(period b * cap b) := by unfold radius; rw [Nat.mul_assoc]; rfl
  omega

end Alphabet

open Alphabet
theorem Fold.packet_channels {w : Word} (f : Fold w) (b R T : ℕ) (pos : 0 < b)
    (big : 10^12*radius b ≤ R) (align : 100*R ≤ T) :
    ∃ E F G : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w (base b) (cap b)).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost (cap b) ∧
      G.card ≤ (E.card + F.card + (programSeeds w (seven b pos)).card) * (4*radius b+1)^3 ∧
      ∀ i : Idx w, i ∉ G → f.Local (seven b pos) R T (f.pos i) (2*radius b) ∧
        (Center i → f.Synchronized (seven b pos) R T i ∧
          f.ChannelsAt (seven b pos) R T (radius b) (108*b) i) := by
  obtain ⟨size,cost,space,pad⟩ := packet_scale pos big
  obtain ⟨E,F,G,c1,c2,c3,clean⟩ := f.sync (seven b pos) R T (2*radius b) size align cost
  rw [show 2*(2*radius b) = 4*radius b by omega] at c3
  refine ⟨E,F,G,c1,c2,c3,?_⟩
  intro i out
  obtain ⟨ok,syn⟩ := clean i out
  exact ⟨ok,fun mid => ⟨syn mid,(ok.shrink pad).channels ⟨size,align⟩ space mid⟩⟩

end FccHP
