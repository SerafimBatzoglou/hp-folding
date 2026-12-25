module

public import SquareHP.Ribbon
public import SquareHP.PrintedLanes

/-! Translate local runs to the longitudinal position of the center
    lane. Other lanes may take different amounts of time. -/
@[expose] public section
namespace SquareHP.Draw

def point (c : Times) (r k : ℕ) : Site := (c 2 k,r)
def localize (c : Times) (k : ℕ) (p : Site) : Site := (p.1-c 2 k,p.2)
def liftRegions (c : Times) (S : ℕ → Regions) (k : ℕ) : Regions :=
  fun r p => S k r (localize c k p)

theorem Run.ends {a b n S} (r : Run a b n S) : S a ∧ S b := by
  obtain ⟨pos,f,l,t,_,_,u⟩ := r
  rw [← l,← t]
  exact ⟨u _ pos,u _ (by omega)⟩

theorem Run.shiftX {a b n S} (r : Run a b n S) (x : ℤ) :
    Run (a.1+x,a.2) (b.1+x,b.2) n (fun p => S (p.1-x,p.2)) := by
  apply r.transform (fun p => (p.1+x,p.2))
  · intro u v e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  · intro u v e
    have := unit_cases e
    apply neighbor
    dsimp
    omega
  intro p h
  simpa

structure Horizontal (c : Times) (S : ℕ → Regions) : Prop where
  mono : ∀ r, r ≤ 4 → StrictMono (c r)
  span : ∀ k, Parallel (c 2 (k+1)-c 2 k) (fun r => c r (k+1)-c r k) (S k)

namespace Horizontal
variable {c : Times} {S : ℕ → Regions} (H : Horizontal c S)
include H

theorem step (k : ℕ) : Ribbon c (point c) k (k+1) (liftRegions c S k) := by
  refine ⟨?_,fun r a t b p => (H.span k).exclusive r a t b (localize c k p)⟩
  intro r a
  have u := ((H.span k).run r a).shiftX (c 2 k)
  have l := H.mono 2 (by decide) (show k < k+1 by omega)
  have h := H.mono r a (show k < k+1 by omega)
  simp only [zero_add,show (↑(c 2 (k+1)-c 2 k:ℕ):ℤ)+c 2 k = c 2 (k+1) by omega] at u
  exact Reads.single (n := c r (k+1)-c r k) u (by omega)

theorem at_start {k r : ℕ} (a : r ≤ 4) : liftRegions c S k r (point c r k) := by
  simpa only [liftRegions,point,localize,sub_self] using ((H.span k).run r a).ends.1

theorem at_end {k r : ℕ} (a : r ≤ 4) : liftRegions c S k r (point c r (k+1)) := by
  have l := H.mono 2 (by decide) (show k < k+1 by omega)
  simpa only [liftRegions,point,localize,Nat.cast_sub l.le] using ((H.span k).run r a).ends.2

theorem join {a b : ℕ} (ab : a < b) (safe : Compatible (point c) a b (liftRegions c S)) :
    Ribbon c (point c) a b (extent (liftRegions c S) a b) :=
  Ribbon.assemble (fun r h => (H.mono r h).monotone) ab (fun k _ _ => H.step k) safe

end Horizontal
end SquareHP.Draw
