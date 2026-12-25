module

public import HP3D.SixExtent

/-! Assemble a whole row, preserving every skipped residue and summing its return payment. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns
namespace Line

variable {P : Permission} {x z : ℤ} {s : Line} {w : Cell} {c : Chunk}

theorem left_touch (a : w ∈ c.area x z)
    (b : w ∈ link P (x+c.n-1) z c.last s.first.first) :
    w = pt (x+c.n-1) c.last z := by
  obtain ⟨r,_,t,_,_,_,g⟩ := c.bounds a
  have l : w 0=x+c.n-1 := by have := b.1; omega
  exact extCell l (le_antisymm (g l) ((b.2.2.1 r).1 l)) r

theorem right_touch (a : w ∈ c.area x z ∪ link P (x+c.n-1) z c.last s.first.first)
    (b : w ∈ box P (x+c.n) z s) :
    w = pt (x+c.n) s.first.first z := by
  obtain ⟨f,_,_,j,_⟩ := bounds b
  rcases a with a|a
  · have := (c.bounds a).2.2.1; omega
  have l : w 0=x+c.n := by have := a.1; omega
  obtain ⟨r,u⟩ := j l
  exact extCell l (le_antisymm u ((a.2.2.1 r).2 (by omega))) r

def Fits (P : Permission) (D : Finset Site) (z : ℤ) (fee : ℤ → ℕ)
    (u : ℤ) (a : Chunk) (w : Gaps) (b : Chunk) :=
  Built w (link P u z a.last b.first) (pt u a.last z) (pt (u+1) b.first z)
    (30+10*w.length) ∅ D (w.length-positives w+fee u)

theorem assemble {D : Finset Site} {fee : ℤ → ℕ}
    (a : ForEach (Fits P D z fee) x s) :
    Built s.word (box P x z s) (pt x s.first.first z) (pt (x+s.len-1) s.final.last z)
      s.cost (kept x z s) D (price x fee s) := by
  induction s generalizing x with
  | last c => exact keep (c.placed x z) D
  | cons c w s ih =>
    obtain ⟨h,e⟩ := a
    unfold Fits at h
    rw [sub_add_cancel] at h
    have whole := ((keep (c.placed x z) D).join h (fun _ => left_touch (s:=s))).join
      (ih e) (fun _ => right_touch)
    rw [word,box,first,len,final,cost,kept,price,Nat.cast_add,← add_assoc x]
    simpa only [Finset.union_empty,zero_add] using whole

end Line

end Tiles

end HP3D.Profile.Runs
