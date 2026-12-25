module

public import HP3D.StripProlong

/-! Partial chains with a known next row and an unconsumed suffix of the observed flags. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train
open Detour.Library.Dense

/-- An unfinished row may already have some flags set aside for it.
The funded chain covers the part strictly before those flags. -/
def Reach (M Z : ℕ) (a : Credit) (u : Flags) (i : ℕ) (r : ℤ) :=
  (u=[] ∧ ∃ v, a i v ∧ r ≤ v) ∨
  ∃ j v w, a j v ∧ Stock M Z j i u w ∧ r ≤ 200*(w:ℤ)+v

def Hold (M Z : ℕ) (a : Credit) (u w : Flags) (i : ℕ) (r : ℤ) :=
  ∃ v, u=v++w ∧ Reach M Z a v i r

variable {M Z i j v : ℕ} {a : Credit} {u w t : Flags} {r s : ℤ} {x : Bool}

theorem Reach.weaken (h : Reach M Z a u i r) (l : s ≤ r) : Reach M Z a u i s := by
  rcases h with ⟨e,v,g,p⟩ | ⟨j,v,b,g,c,p⟩
  · exact .inl ⟨e,v,g,l.trans p⟩
  exact .inr ⟨j,v,b,g,c,l.trans p⟩

theorem Reach.spend (h : Reach M Z a u i r) (p : Stock M Z i j t v)
    (l : s ≤ r + 200*(v:ℤ)) : Reach M Z a (u++t) j s := by
  right
  rcases h with ⟨rfl,w,g,b⟩ | ⟨k,w,d,g,c,b⟩
  · exact ⟨i,w,v,g,p,by omega⟩
  exact ⟨k,w,d+v,g,c.join p,by omega⟩

theorem Hold.wait (h : Hold M Z a u w i r) (l : s ≤ r) :
    Hold M Z a (u++[x]) (w++[x]) i s := by
  obtain ⟨v,rfl,p⟩ := h
  exact ⟨v,List.append_assoc ..,p.weaken l⟩

theorem Hold.spend (h : Hold M Z a u w i r) (p : Stock M Z i j (w++[x]) v)
    (l : s ≤ r + 200*(v:ℤ)) : Hold M Z a (u++[x]) [] j s := by
  obtain ⟨e,rfl,g⟩ := h
  rw [List.append_assoc]
  exact ⟨_,(List.append_nil _).symm,g.spend p l⟩

theorem Hold.prolong (h : Hold M Z a u [] i r) (e : u ≠ []) (b : u.length ≤ Z)
    (l : s ≤ r) : Hold M Z a (u++[x]) [] i s := by
  obtain ⟨v,q,y⟩ := h
  rw [List.append_nil] at q
  subst v
  rcases y with ⟨t,_⟩|⟨j,w,d,g,c,p⟩
  · exact (e t).elim
  exact ⟨_,(List.append_nil _).symm,.inr ⟨j,w,d,g,c.longer x b,l.trans p⟩⟩

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
