module

public import FccHP.Attachment

/-! The common slope on bare cuts agrees across the whole interior.
The induction skips the two cuts touching each marker. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t : ℤ}

def Bare (l u : ℤ → ℤ) (z : ℤ) := u z = l z + 1 ∧ u (z+1) = l (z+1) + 1

namespace Oriented
variable (a : f.Oriented x d v p q N k l u)

include a in
theorem straight (m : Deep N z) (h : Bare l u (z-1)) (g : Bare l u z) :
    u z-u (z-1) = u (z+1)-u z := by
  by_contra ne
  have b : a.slab.top.Valley z ∨ a.slab.bottom.Valley z := by
    have l1 := a.slab.high (z-1)
    have l2 := a.slab.high z
    rw [sub_add_cancel] at l1
    unfold Bare at h g
    simp only [Panel.Valley,Slab.top,Slab.bottom]
    omega
  obtain ⟨r,s,e,k'⟩ := a.valley_near m b
  unfold Bare at h g
  unfold Marker at k'
  rcases (show r = z-1 ∨ r = z ∨ r = z+1 by omega) with rfl|rfl|rfl <;> omega

include a in
theorem skip_marker (m : Deep N z) (h : Marker l u z) :
    u (z-1)-u (z-2) = u (z+2)-u (z+1) := by
  rcases a.toStrip.orientation a.long m h with k'|k' <;> omega

include a in
theorem common (mz : Deep N z) (mt : Deep N t) (h : Bare l u z) (g : Bare l u t)
    (ord : z ≤ t) : u (z+1)-u z = u (t+1)-u t := by
  have walk (n : ℕ) (r : ℤ) (mr : Deep N r) (b : Bare l u r)
      (le : r ≤ t) (len : t ≤ r+n) : u (r+1)-u r = u (t+1)-u t := by
    induction n generalizing r with
    | zero => rw [show r = t by omega]
    | succ n ih =>
      by_cases e : r = t
      · rw [e]
      have next : Deep N (r+1) := by unfold Deep at *; omega
      by_cases b' : Bare l u (r+1)
      · have v := a.straight next (by rw [add_sub_cancel_right]; exact b) b'
        rw [add_sub_cancel_right] at v
        exact v.trans (ih _ next b' (by omega) (by omega))
      have mark : Marker l u (r+2) := by
        refine (a.toStrip.thickness (z := r+2) (by unfold Deep at *; unfold InRows; omega)).resolve_left ?_
        exact fun q' => b' ⟨b.2,by rw [show r+1+1 = r+2 by omega]; exact q'⟩
      have step : r+3 ≤ t := by
        have x1 := g.1
        have x2 := g.2
        unfold Marker at mark
        by_contra! no
        rcases (show t = r+1 ∨ t = r+2 by omega) with w'|w'
        · rw [w',show r+1+1 = r+2 by omega] at x2
          omega
        · rw [w'] at x1
          omega
      have pad : Deep N (r+2) := by unfold Deep at *; omega
      have e1 := a.skip_marker pad mark
      rw [show r+2-1 = r+1 by omega,show r+2-2 = r by omega,
        show r+2+2 = r+3+1 by omega,show r+2+1 = r+3 by omega] at e1
      have b3 : Bare l u (r+3) := by
        exact ⟨a.toStrip.nearby_thin a.long pad mark (by omega) (by omega),
          a.toStrip.nearby_thin a.long pad mark (by omega) (by omega)⟩
      exact e1.trans (ih _ (by unfold Deep at *; omega) b3 step (by omega))
  exact walk (t-z).toNat z mz h ord (by omega)

end Oriented
end FccHP.Fold
