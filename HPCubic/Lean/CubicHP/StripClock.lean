module

public import CubicHP.StripTrack

/-! Read the two tracks of either color in opposite spatial orders.
Use the same absolute clock on the tracks and throughout the tip. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def ahead (a : Clock) (k : ℕ) := a k-a 0
def back (a : Clock) (m k : ℕ) := a m-a (m-k)

def out (o : Bool) (a : Clock) (n : ℕ) : Line :=
  fun i => track o false (ahead a) n (i-a 0)

def inward (o : Bool) (a : Clock) (m n : ℕ) : Line :=
  fun i => track o true (back a m) n (a m-i)

structure Asc (a : Clock) (m : ℕ) : Prop where
  parity : ∀ i j, i ≤ m → j ≤ m → a i % 2 = a j % 2
  strict : ∀ i j, i < j → j ≤ m → a i < a j

variable {u v a : Clock} {H : ℕ → Prop} {m n h i j k : ℕ}

theorem Series.primary (p : Series H h u v) : Asc u h :=
  ⟨fun _ _ l r => (p.early _ l).1.trans (p.early _ r).1.symm,p.left⟩

theorem Series.secondary (p : Series H h u v) : Asc v (h+2) :=
  ⟨fun _ _ l r => (p.late _ l).1.trans (p.late _ r).1.symm,p.right⟩

namespace Asc
variable (p : Asc a m)
include p

theorem mono (l : i ≤ j) (r : j ≤ m) : a i ≤ a j := by
  rcases l.eq_or_lt with rfl|t
  · exact le_rfl
  exact (p.strict _ _ t r).le

theorem gap (l : i < j) (r : j ≤ m) : a i + 2 ≤ a j := by
  have := p.strict _ _ l r
  have := p.parity i j (by omega) r
  omega

theorem forward (l : n ≤ m) : Single.Rhythm true (ahead a) n := by
  refine ⟨by simp [ahead],?_,?_⟩
  · intro i r
    have := p.parity 0 i (by omega) (by omega)
    unfold ahead
    omega
  intro i j e b
  have := p.strict _ _ e (by omega)
  have := p.mono (Nat.zero_le i) (by omega)
  unfold ahead
  omega

theorem backward (l : n ≤ m) : Single.Rhythm true (back a m) n := by
  refine ⟨by simp [back],?_,?_⟩
  · intro i r
    have := p.parity m (m-i) le_rfl (by omega)
    unfold back
    omega
  intro i j e b
  have := p.strict (m-j) (m-i) (by omega) (by omega)
  have := p.mono (Nat.sub_le m i) le_rfl
  unfold back
  omega

theorem out_trail (o : Bool) (l : n ≤ m) : Trail (out o a n) (a 0) (a n) := by
  have r := track_run o false (p.forward l)
  refine ⟨p.mono (Nat.zero_le _) l,?_,?_⟩
  · intro i u b j t s e
    have := r.simple (i-a 0) (Nat.sub_le_sub_right b _) (j-a 0) (Nat.sub_le_sub_right s _) e
    omega
  intro i u b
  simp only [out,show i+1-a 0 = i-a 0+1 by omega]
  exact r.step _ (by unfold ahead; omega)

theorem in_trail (o : Bool) (l : n ≤ m) :
    Trail (inward o a m n) (a (m-n)) (a m) := by
  have r := track_run o true (p.backward l)
  refine ⟨p.mono (Nat.sub_le _ _) le_rfl,?_,?_⟩
  · intro i u b j t s e
    have := r.simple (a m-i) (Nat.sub_le_sub_left u _) (a m-j) (Nat.sub_le_sub_left t _) e
    omega
  intro i u b
  simp only [inward,show a m-i = a m-(i+1)+1 by omega]
  exact adj_symm (r.step _ (by unfold back; omega))

theorem out_peg (o : Bool) (l : n ≤ m) (b : k ≤ n) :
    out o a n (a k) = peg o false k :=
  track_at o false (p.forward l) b

theorem in_peg (o : Bool) (l : n ≤ m) (b : k ≤ n) :
    inward o a m n (a (m-k)) = peg o true k :=
  track_at o true (p.backward l) b

theorem out_lane (o : Bool) (l : n ≤ m) (b : i ≤ a n) : Lane o false n (out o a n i) :=
  track_lane o false (p.forward l) (Nat.sub_le_sub_right b _)

theorem in_lane (o : Bool) (l : n ≤ m) (b : a (m-n) ≤ i) : Lane o true n (inward o a m n i) :=
  track_lane o true (p.backward l) (Nat.sub_le_sub_left b _)

end Asc
end CubicHP.Ratio.Double
