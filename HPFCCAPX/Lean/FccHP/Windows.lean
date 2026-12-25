module

public import FccHP.Census

/-! The full P-end window count on each face at any two successive
markers satisfying the finite margins. -/
@[expose] public section
namespace FccHP.Fold
open Panel
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t L U : ℤ}

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

theorem top_census (c : Corridor N M l u z t L U) :
    Nonempty (a.slab.top.Census k M t (z+1) L U (2*(t-z).toNat)) := by
  have lt := c.markers.lt
  have mz := c.deep ⟨le_rfl,lt.le⟩
  have mt := c.deep ⟨lt.le,le_rfl⟩
  have rt := c.margin ⟨lt.le,le_rfl⟩
  have cols := c.cols
  have rows := c.rows
  have peak := (a.toStrip.peaks (by omega) c.markers.right).1
  apply a.slab.top.census (z := z+1) (t := t) c.ord rt (by omega)
    (by rw [Int.card_Icc,show t+1-(z+1) = t-z by omega]) _ (a.stray_bound c)
    (fun _ h => a.top_crossing c h)
  · intro b h e
    obtain ⟨j,lo,hi,g⟩ := h
    obtain ⟨v,endEq⟩ := e
    have pos := b.two
    have bound : b.len ≤ M := b.bound
    have s := a.toRising.top_span mz mt c.markers (j := j) (n := b.len)
      (by unfold Margin; omega) (by unfold Margin; omega) (b.walk f).alternating (by omega)
      ((f.prefix_start _).trans g) endEq
    have := s.1
    omega
  · intro j lo hi
    exact a.emit _ rfl peak (by omega) (by omega)

theorem bottom_census (c : Corridor N M l u z t L U) :
    Nonempty (a.slab.bottom.Census k M z (t-1) L U (2*(t-z).toNat)) := by
  have lt := c.markers.lt
  have mz := c.deep ⟨le_rfl,lt.le⟩
  have mt := c.deep ⟨lt.le,le_rfl⟩
  have rz := c.margin ⟨le_rfl,lt.le⟩
  have cols := c.cols
  have rows := c.rows
  have peak := (a.toStrip.peaks (by omega) c.markers.left).2
  apply a.slab.bottom.census (z := z) (t := t-1) c.ord rz (by omega)
    (by rw [Int.card_Icc,show t-1+1-z = t-z by omega]) _ (a.stray_bound c)
    (fun _ h => a.bottom_crossing c h)
  · intro b h e
    obtain ⟨j,lo,hi,g⟩ := h
    obtain ⟨v,endEq⟩ := e
    have pos := b.two
    have bound : b.len ≤ M := b.bound
    have s := a.toRising.bottom_span mz mt c.markers (j := j) (n := b.len)
      (by unfold Margin; omega) (by unfold Margin; omega) (b.walk f).alternating (by omega)
      ((f.prefix_start _).trans g) endEq
    have := s.1
    omega
  · intro j lo hi
    exact a.emit _ rfl peak (by omega) (by omega)

end Bounded

namespace Panel.Census
variable {a : f.Panel N} {D : ℕ}

theorem width (c : a.Census k M z t L U D) (many : 5 ≤ (Finset.Icc L U).card) :
    D ≤ M := by
  have := c.count
  have := c.missed
  obtain ⟨b,g⟩ := Finset.card_pos.mp (show 0 < (a.reached c.sent t).card by omega)
  exact (c.lower _ g).trans b.bound

end Panel.Census
end FccHP.Fold
