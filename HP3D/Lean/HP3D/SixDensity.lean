module

public import HP3D.SixOrient

/-! A uniform conversion from small column spans to short HP subwords, valid also for reversed panels and for both discarded flanks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

def Dense (m : ℕ) (w : Gaps) :=
  ∀ a b c : Gaps, w=a++b++c → b.length ≤ m+50*Columns.span b

variable {m : ℕ} {w p q : Gaps} {l : Line}

theorem Dense.rev (d : Dense m w) : Dense m w.reverse := by
  intro a b c h
  have t := d c.reverse b.reverse a.reverse (by
    simpa using congrArg List.reverse h)
  rw [List.length_reverse,show Columns.span b.reverse=Columns.span b from span_orient true b] at t
  exact t

theorem Dense.inner {b : Gaps} (d : Dense m w) (h : w=p++b++q) : Dense m b := by
  intro x y z e
  exact d (p++x) y (z++q) (by rw [h,e]; simp)

theorem dense {L : Limit} {χ C : ℝ} (h : Supply L χ C) :
    ∀ᶠ t in L.net, ∀ i n : ℕ, i+n ≤ t.len → ∀ r : Bool,
      Dense t.span (orient r (t.partWord i n)) := by
  filter_upwards [h.window] with t u
  intro i n e r
  suffices d : Dense t.span (t.partWord i n) by cases r; exact d; exact d.rev
  intro a b c f
  by_cases g : t.span ≤ b.length
  · have y := t.size_part e
    rw [f,List.length_append,List.length_append] at y
    have v := u (i+a.length) b.length (by omega) g
    rw [← segment_part (l:=n) t (by omega),f] at v
    have s : segment (a++b++c) a.length b.length = b := by
      simp [segment]
    rw [s] at v
    exact v.trans (Nat.le_add_left _ _)
  omega

theorem passive (s : List ℕ) : emitted (s.filter active) = emitted s := by
  rw [← pairMask.size,Line.active_masks,pairMask.size]

theorem ShortRuns.null {s : List ℕ} (h : ShortRuns s) : emitted s = 0 := by
  rw [← passive,h.none]; rfl

theorem total (a b : List ℕ) : emitted (a++b) = emitted a + emitted b := by
  simp [emitted]

theorem Front.zero (h : Front p) : Columns.span p = 0 := by
  obtain ⟨s,e,y⟩ := h.list
  specialize y []
  rw [List.append_nil] at y
  rw [Columns.span,y,total,e.null,zero_add]
  rfl

theorem Back.zero (h : Back q) : Columns.span q = 0 := by
  rcases h with rfl|⟨k,a,rfl,e,y⟩
  · rfl
  rw [Columns.span,sizes,ite_eq_right e.ne']
  exact (y.cons (m:=1) (by decide) (by decide)).null

theorem Exact.width (h : Exact l) : Columns.span l.word = l.len := by
  rw [Columns.span,← passive,h.kept,Line.emitted_size]

theorem Part.flanks (h : Part w p l q) (d : Dense m w) :
    p.length ≤ m ∧ q.length ≤ m ∧ Dense m l.word := by
  obtain ⟨g,a,_,b⟩ := h
  have x := d [] p (l.word++q) (by rw [g]; simp)
  have y := d (p++l.word) q [] (by rw [g]; simp)
  rw [a.zero] at x
  rw [b.zero] at y
  exact ⟨by omega,by omega,d.inner g⟩

end Parse

end Tiles

end HP3D.Profile.Runs
