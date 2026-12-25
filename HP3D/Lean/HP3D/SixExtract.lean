module

public import HP3D.SixSkipped

/-! Extract an exact nonempty line whenever at least one run is retained. Only short runs remain on the two flanks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

def Exact : Line → Prop
  | .last _ => True
  | .cons _ w s => Skip w ∧ Exact s

def raw (m : ℕ) (h : 3 ≤ m) : Chunk := ⟨m,h,none,by simp⟩

def Part (a : Gaps) (p : Gaps) (l : Line) (q : Gaps) :=
  a=p++l.word++q ∧ Front p ∧ Exact l ∧ Back q

theorem parse (a : Gaps) :
    ShortRuns (sizes 1 a) ∨ ∃ p l q, Part a p l q := by
  induction a using by_runs with
  | last m e =>
    by_cases h : 3 ≤ m
    · exact .inr ⟨[],.last (raw m h),[],List.append_nil _ |>.symm,.nil,trivial,.inl rfl⟩
    left
    rw [single e]
    exact ShortRuns.cons (by simp [ShortRuns]) e (by omega)
  | more m k a e d ih =>
    rcases ih with u|⟨p,l,q,rfl,h,g,b⟩
    · by_cases f : 3 ≤ m
      · exact .inr ⟨[],.last (raw m f),k::a,rfl,.nil,trivial,.inr ⟨k,a,rfl,d,u⟩⟩
      left
      rw [more e d]
      exact u.cons e (by omega)
    right
    by_cases f : 3 ≤ m
    · refine ⟨[],.cons (raw m f) (k::p) l,q,?_,.nil,⟨⟨k,p,rfl,d,h⟩,g⟩,b⟩
      simp [Line.word,raw]
    exact ⟨solid m++k::p,l,q,by simp,.cons e (by omega) d h,g,b⟩

theorem Exact.kept {l : Line} (h : Exact l) :
    (sizes 1 l.word).filter active = l.feed := by
  induction l with
  | last c =>
    rw [Line.word,single (by have := c.large; omega)]
    simp [active,c.large,Line.feed,Line.chunks]
  | cons c w l ih =>
    obtain ⟨u,g⟩ := h
    obtain ⟨s,d,e⟩ := u.sizes
    rw [Line.word,e,single (by have := c.large; omega),
      List.filter_append,List.filter_append,d.none,ih g]
    simp [active,c.large,Line.feed,Line.chunks]

theorem Part.kept {a p q : Gaps} {l : Line} (h : Part a p l q) :
    (sizes 1 a).filter active = l.feed := by
  obtain ⟨rfl,g,b,t⟩ := h
  obtain ⟨s,u,e⟩ := g.list
  rw [List.append_assoc,e,List.filter_append,u.none,List.nil_append]
  rcases t with rfl|⟨k,t,rfl,d,y⟩
  · rw [List.append_nil,b.kept]
  rw [split d,List.filter_append,y.none,List.append_nil,b.kept]

theorem extract (w : Gaps) (h : 0 < Columns.span w) : ∃ p l q, Part w p l q := by
  rcases parse w with a|a
  · have e := Line.active_masks pairMask (sizes 1 w)
    rw [a.none] at e
    change 0 < emitted _ at h
    rw [← pairMask.size,← e] at h
    exact (Nat.lt_irrefl _ h).elim
  exact a

end Parse

end Tiles

end HP3D.Profile.Runs
