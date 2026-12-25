module

public import FccHP.Reverse

/-! In normalized coordinates the two face heights are determined by
the marker indicator. This describes every cut of the inner patch. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z : ℤ}

instance (l u : ℤ → ℤ) (z : ℤ) : Decidable (Marker l u z) := by
  unfold Marker; infer_instance

def flag (l u : ℤ → ℤ) (z : ℤ) : ℤ := if Marker l u z then 1 else 0

namespace Rising
variable (a : f.Rising x d v p q N k l u)

include a in
theorem normal_cut (m : Deep N z) (h : Bare l u z) : u (z+1) = u z := by
  have len := a.long
  have wide := a.wide
  have r := a.toStrip.origin_marker
  have h0 : Deep N 0 := by unfold Deep; omega
  have m0 : Deep N (-2) := by unfold Deep; omega
  have b : Bare l u (-2) :=
    ⟨a.toStrip.nearby_thin len h0 r (by omega) (by omega),
      a.toStrip.nearby_thin len h0 r (by omega) (by omega)⟩
  have init : u (-2+1) = u (-2) := by rw [show (-2 : ℤ)+1 = -1 by decide]; exact a.start
  rcases le_total z (-2) with e|e
  · have := a.toOriented.common m m0 h b e
    omega
  · have := a.toOriented.common m0 m b h e
    omega

include a in
theorem distance (m : InRows N z) : u z = l z+1+flag l u z := by
  unfold flag
  rcases a.toStrip.thickness m with e|e
  · have h : ¬ Marker l u z := by unfold Marker; omega
    rw [ite_eq_right h,add_zero,e]
  · rw [ite_eq_left e]
    unfold Marker at e
    omega

include a in
theorem pattern (m : Deep N z) :
    u (z+1) = u z - flag l u z ∧ l (z+1) = l z - flag l u (z+1) := by
  have near : InRows N z := by unfold Deep at m; unfold InRows; omega
  have next : InRows N (z+1) := by unfold Deep at m; unfold InRows; omega
  have h := a.distance near
  have e := a.distance next
  have inc := a.slab.high z
  have dec := a.slab.low z
  by_cases b : Marker l u z
  · have j := (a.toStrip.peaks (by unfold Deep at m; omega) b).1.2
    change u (z+1) = u z-1 at j
    have k' : flag l u z = 1 := ite_eq_left b
    omega
  have k' : flag l u z = 0 := ite_eq_right b
  by_cases c : Marker l u (z+1)
  · have j := (a.toStrip.peaks (by unfold Deep at m; omega) c).1.1
    change u (z+1) = u (z+1-1) at j
    rw [add_sub_cancel_right] at j
    omega
  have flat := a.normal_cut m ⟨(a.toStrip.thickness near).resolve_right b,
    (a.toStrip.thickness next).resolve_right c⟩
  omega

theorem before_after (m : Deep N z) (b : Marker l u z) :
    a.slab.bottom.Valley (z-1) ∧ a.slab.top.Valley (z+1) := by
  have init := a.toStrip.nearby_thin (t := z-2) a.long m b (by omega) (by omega)
  have ref : u (z+2) = u (z+1) ∨ u (z-1) = u (z-2) := by
    by_cases pos : z ≤ 0
    · left
      have L := a.long
      have W := a.wide
      have j := a.normal_cut (z := z+1) (by unfold Deep at *; omega)
        ⟨a.toStrip.nearby_thin a.long m b (by omega) (by omega),
          a.toStrip.nearby_thin a.long m b (by omega) (by omega)⟩
      rwa [show z+1+1 = z+2 by omega] at j
    · right
      have L := a.long
      have W := a.wide
      have j := a.normal_cut (z := z-2) (by unfold Deep at *; omega)
        ⟨init,a.toStrip.nearby_thin a.long m b (by omega) (by omega)⟩
      rwa [show z-2+1 = z-1 by omega] at j
  rcases a.toStrip.orientation a.long m b with e|e
  · exact e.2.2
  · omega

end Rising
end FccHP.Fold
