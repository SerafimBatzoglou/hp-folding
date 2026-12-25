module

public import HP3D.SixScan

/-! A successful physical pair takes its two abscissae in increasing order. A reversed row must interchange the triple masks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns
namespace Line

open Columns

def Match (s : Line) (a : Gaps) (rev : Bool) :=
  (sizes 1 a).filter active = s.stream rev

theorem active_masks {k : ℕ} (p : Mask k) (l : List ℕ) :
    (l.filter active).flatMap p.signal = l.flatMap p.signal := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    by_cases e : 3 ≤ m
    · simp [active,e,ih]
    have t : p.signal m=[] := List.eq_nil_of_length_eq_zero (by rw [p.len,width,ite_eq_right e])
    simp [active,e,ih,t]

def pairAt (s : Line) (x : ℤ) (rev : Bool) (i : ℕ) :=
  if rev then x+s.len-2-i else x+i

variable {s : Line} {a : Gaps} {rev : Bool} {x : ℤ} {i : ℕ}

theorem Match.read {k : ℕ} {p : Mask k} (t : s.Match a rev)
    (h : (p.word a)[i]? = some true) (x : ℤ) :
    ∃ (c : Chunk) (j : ℕ), (p.signal c.m)[j]? = some true ∧
      ∀ d : ℤ, 1 ≤ j+d → j+d+1 < c.n → vacant x (s.address x rev (i+d)) s := by
  rw [Mask.word,← active_masks,t] at h
  exact read_at h _

theorem Match.pair (t : s.Match a rev) (h : (pairMask.word a)[i]? = some true) (x : ℤ) :
    vacant x (s.pairAt x rev i) s ∧ vacant x (s.pairAt x rev i + 1) s := by
  obtain ⟨c,j,e,l⟩ := t.read h x
  rw [pair_rule] at e
  have v := l 0 (by omega) (by unfold Chunk.n; omega)
  have w := l 1 (by omega) (by unfold Chunk.n; omega)
  cases rev <;> simp [address,pairAt] at v w ⊢
  · exact ⟨v,by rwa [add_assoc]⟩
  constructor
  · rwa [show x+s.len-2-i = x+s.len-1-(i+1) by omega]
  rwa [show x+s.len-2-i+1 = x+s.len-1-i by omega]

theorem Match.triple (t : s.Match a rev) (left : Bool)
    (h : ((tripleMask (xor left rev)).word a)[i]? = some true) (x : ℤ) :
    vacant x (s.pairAt x rev i + (if left then -1 else 2)) s := by
  obtain ⟨c,j,e,l⟩ := t.read h x
  unfold Chunk.n at l
  cases left <;> cases rev <;> simp [tripleMask,pairAt,address,left_rule,right_rule] at e l ⊢
  · rw [add_assoc]; exact l 2 (by omega) (by omega)
  · rw [show x+s.len-2-i+2=x+s.len-1-(i+ -1) by omega]; exact l (-1) (by omega) (by omega)
  · rw [add_assoc]; exact l (-1) (by omega) (by omega)
  rw [show x+s.len-2-i+ -1=x+s.len-1-(i+2) by omega]; exact l 2 (by omega) (by omega)

end Line

end Tiles

end HP3D.Profile.Runs
