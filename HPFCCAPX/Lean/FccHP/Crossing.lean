module

public import FccHP.Stray

/-! Every piece starting at a prescribed P end is confined. Except at
the four residual H sites it spans the strip. -/
@[expose] public section
namespace FccHP.Fold
open Panel
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t L U r s j : ℤ} {b : Piece w k M}

namespace Panel
variable (a : f.Panel N)

def Arrives (b : Piece w k M) (r : ℤ) := ∃ s, f.pos b.finish = a.base r s

theorem terminal_row (mz : Margin N M r) (mj : Margin N M j)
    (col : L ≤ j ∧ j ≤ U) (start : f.pos b.start = a.outer r j)
    (conf : a.Confined z t b.len (f.prefixPath b.start)) :
    ∃ y v, (z ≤ y ∧ y ≤ t) ∧ (L-M ≤ v ∧ v ≤ U+M) ∧ f.pos b.finish = a.base y v := by
  have pos := b.two
  have bound : b.len ≤ M := b.bound
  have init : f.prefixPath b.start 0 = a.outer r j := (f.prefix_start _).trans start
  obtain ⟨y,v,h,eq⟩ := a.to_finish mz mj (show 0 < b.len by omega) (.inr init)
  obtain ⟨q',v',lo,hi,g⟩ := conf (b.len-1) (by omega)
  have same := (a.unique g (z' := y) (j' := v) (.inl eq)).1
  unfold Within at h
  exact ⟨y,v,by omega,by omega,eq⟩

end Panel

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem emit (p' : f.Panel N) (org : p'.origin = x) (pk : p'.Peak r)
    (mr : -(N : ℤ) < r ∧ r < N) (mj : -(N : ℤ) < j ∧ j < N) :
    ∃ b : Piece w k M, f.pos b.start = p'.outer r j := by
  have sr : Small N r := by unfold Small; omega
  have sj : Small N j := by unfold Small; omega
  have near := p'.outer_near sr sj
  rw [org] at near
  exact a.at_white (box_mono near (by omega)) (p'.colors sr sj).2 (p'.peak_mark mr mj pk)

theorem top_crossing (c : Corridor N M l u z t L U) (h : a.slab.top.Emitted b t L U) :
    a.slab.top.Confined (z+1) t b.len (f.prefixPath b.start) ∧
    (a.slab.top.Arrives b (z+1) ∨ f.pos b.finish ∈ a.stray z t L U) := by
  obtain ⟨j,lo,hi,e⟩ := h
  have lt := c.markers.lt
  have sz := c.margin ⟨lt.le,le_rfl⟩
  have sj := c.axial ⟨lo,hi⟩
  have len : b.len ≤ M := b.bound
  have long : 5 ≤ b.len := by have := a.long; have := b.long; unfold Piece.len; omega
  have conf := a.toRising.top_confined (c.deep ⟨le_rfl,lt.le⟩) (c.deep ⟨lt.le,le_rfl⟩)
    c.markers (by unfold Margin at *; omega) (j := j) (by unfold Margin at *; omega)
    (b.walk f) long ((f.prefix_start _).trans e)
  obtain ⟨r,v,g,h',eq⟩ := a.slab.top.terminal_row sz sj ⟨lo,hi⟩ e conf
  have gap := a.slab.gap (z := r) (by have := c.rows; unfold Small; omega)
  rw [Slab.top_base] at eq
  refine ⟨conf,?_⟩
  rcases a.endpoints c (by omega) h' (by omega) eq with ⟨m,_⟩|bad|s'
  · exact .inl ⟨v,by rw [Slab.top_base,← m]; exact eq⟩
  · omega
  · exact .inr s'

theorem bottom_crossing (c : Corridor N M l u z t L U) (h : a.slab.bottom.Emitted b z L U) :
    a.slab.bottom.Confined z (t-1) b.len (f.prefixPath b.start) ∧
    (a.slab.bottom.Arrives b (t-1) ∨ f.pos b.finish ∈ a.stray z t L U) := by
  obtain ⟨j,lo,hi,e⟩ := h
  have lt := c.markers.lt
  have sz := c.margin ⟨le_rfl,lt.le⟩
  have sj := c.axial ⟨lo,hi⟩
  have len : b.len ≤ M := b.bound
  have long : 5 ≤ b.len := by have := a.long; have := b.long; unfold Piece.len; omega
  have conf := a.toRising.bottom_confined (c.deep ⟨le_rfl,lt.le⟩) (c.deep ⟨lt.le,le_rfl⟩)
    c.markers (by unfold Margin at *; omega) (j := j) (by unfold Margin at *; omega)
    (b.walk f) long ((f.prefix_start _).trans e)
  obtain ⟨r,v,g,h',eq⟩ := a.slab.bottom.terminal_row sz sj ⟨lo,hi⟩ e conf
  have gap := a.slab.gap (z := r) (by have := c.rows; unfold Small; omega)
  rw [Slab.bottom_base] at eq
  refine ⟨conf,?_⟩
  rcases a.endpoints c (by omega) h' (by omega) eq with bad|⟨m,_⟩|s'
  · omega
  · exact .inl ⟨v,by rw [Slab.bottom_base,← m]; exact eq⟩
  · exact .inr s'

end Bounded
end FccHP.Fold
