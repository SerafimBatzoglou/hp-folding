module

public import HP3D.SixFree

/-! Read the column masks in either direction, including when the chain traverses the row from right to left. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns
namespace Line

open Columns

def feed (s : Line) := s.chunks.map Chunk.m

def stream (s : Line) (rev : Bool) := if rev then s.feed.reverse else s.feed

def address (s : Line) (x : ℤ) (rev : Bool) (i : ℤ) :=
  if rev then x+s.len-1-i else x+i

theorem emitted_size (s : Line) : emitted s.feed = s.len := by
  rw [length,feed,emitted,List.map_map]
  rfl

theorem scan_size {k : ℕ} (s : Line) (rev : Bool) (p : Mask k) :
    ((s.stream rev).flatMap p.signal).length = s.len := by
  rw [p.size,← emitted_size]
  cases rev <;> simp [stream,emitted,List.map_reverse]

variable {s : Line} {rev : Bool} {k i : ℕ} {p : Mask k}

theorem read_at (h : ((s.stream rev).flatMap p.signal)[i]? = some true) (x : ℤ) :
    ∃ (c : Chunk) (j : ℕ), (p.signal c.m)[j]? = some true ∧
      ∀ d : ℤ, 1 ≤ j+d → j+d+1 < c.n →
        vacant x (s.address x rev (i+d)) s := by
  induction s generalizing x i with
  | last c =>
    simp [stream,feed,chunks] at h
    refine ⟨c,i,h,?_⟩
    intro d a b
    cases rev <;> simp [vacant,address,len] <;> omega
  | cons c w s ih =>
    cases rev with
    | false =>
      change (p.signal c.m ++ (s.stream false).flatMap p.signal)[i]? = some true at h
      rw [List.getElem?_append,p.len] at h
      split at h
      · refine ⟨c,i,h,?_⟩
        intro d a b
        left
        simp [address]; omega
      obtain ⟨t,j,u,g⟩ := ih h (x+c.n)
      refine ⟨t,j,u,?_⟩
      intro d a b
      right
      have e := g d a b
      simp only [address,Bool.false_eq_true,ite_false] at e ⊢
      rwa [show x+(i+d)=x+c.n+((↑(i-width c.m):ℤ)+d) by unfold Chunk.n; omega]
    | true =>
      have eq : (cons c w s).stream true = s.stream true ++ [c.m] := by
        simp [stream,feed,chunks]
      rw [eq,List.flatMap_append,List.flatMap_singleton,List.getElem?_append,scan_size] at h
      split at h
      · obtain ⟨t,j,u,g⟩ := ih h (x+c.n)
        refine ⟨t,j,u,?_⟩
        intro d a b
        right
        simpa only [address,len,ite_true,Nat.cast_add,add_assoc] using g d a b
      refine ⟨c,i-s.len,h,?_⟩
      intro d a b
      left
      simp [address,len]
      omega

end Line

end Tiles

end HP3D.Profile.Runs
