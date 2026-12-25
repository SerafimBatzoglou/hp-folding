module

public import SquareHP.Minority
public import SquareHP.Diagonal
import Mathlib.Data.Finset.Max

/-! Straightness of the middle of each contact path and peeling a forest. -/
@[expose] public section
namespace SquareHP
open Flux

private def offsets : Finset Site := {(0,0),(-1,0),(0,-1),(-1,-1)}

private theorem right_angle : ∀ u ∈ dirs, ∀ v ∈ dirs, u ≠ v → u ≠ -v →
    ∃ r ∈ offsets, ∀ t ∈ ({(0,0),(1,0),(0,1),(1,1)} : Finset Site),
      r+t ∈ ({0,u,v,u+v} : Finset Site) := by decide +kernel

namespace Fold
variable {w : Word} (f : Fold w) {k : ℕ} {i j r : Idx w}

theorem straight (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (hi : i ∈ hs w) (hj : j ∈ f.mates i) (hr : r ∈ f.mates i) (ne : j ≠ r)
    (dj : (f.mates j).card = 2) (dr : (f.mates r).card = 2) :
    f.pos j - f.pos i = -(f.pos r - f.pos i) := by
  let x := f.pos i
  let u := f.pos j - x
  let v := f.pos r - x
  have uj : x + u = f.pos j := add_sub_cancel _ _
  have vr : x + v = f.pos r := add_sub_cancel _ _
  have diff : u ≠ v := fun e => ne (f.unique (uj.symm.trans ((congrArg (x + ·) e).trans vr)))
  have uj' : u ∈ dirs := (f.mem_mates.mp hj).2.2
  have vr' : v ∈ dirs := (f.mem_mates.mp hr).2.2
  by_contra turn
  obtain ⟨s,_,hit⟩ := right_angle u uj' v vr' diff turn
  have last : f.Occupied (x + (u+v)) := by
    apply f.fill cap priv ⟨j,(f.mem_mates.mp hj).1,rfl,dj⟩
      ⟨r,(f.mem_mates.mp hr).1,rfl,dr⟩ (fun e => ne (f.unique e))
    · rw [← uj, ← add_assoc]
      exact adj_add vr' _
    · rw [← vr, add_comm u v, ← add_assoc]
      exact adj_add uj' _
  have square (t : Site) (ht : t ∈ ({(0,0),(1,0),(0,1),(1,1)} : Finset Site)) :
      f.Occupied (x+s+t) := by
    rw [add_assoc]
    have z := hit t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at z
    rcases z with e|e|e|e
    · rw [e,add_zero]
      exact ⟨i,hi,rfl⟩
    · rw [e,uj]
      exact ⟨j,(f.mem_mates.mp hj).1,rfl⟩
    · rw [e,vr]
      exact ⟨r,(f.mem_mates.mp hr).1,rfl⟩
    · rw [e]
      exact last
  apply f.no_square split (x+s)
  · simpa using square 0 (by decide)
  · rw [show east (x+s) = x+s+(1,0) by ext <;> simp [east]]
    exact square _ (by decide)
  · rw [show north (x+s) = x+s+(0,1) by ext <;> simp [north]]
    exact square _ (by decide)
  · rw [show north (east (x+s)) = x+s+(1,1) by ext <;> simp [north,east]]
    exact square _ (by decide)

theorem peel (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (S : Finset (Idx w)) (sub : S ⊆ hs w) (nonempty : S.Nonempty) :
    ∃ i ∈ S, ((f.mates i) ∩ S).card ≤ 1 := by
  by_contra! H
  have sat (v) (hv : v ∈ S) : (f.mates v).card = 2 := by
    have := (H v hv).trans_le (Finset.card_le_card Finset.inter_subset_left)
    have := f.degree_le cap (sub hv)
    omega
  obtain ⟨a,ha,top⟩ := S.exists_max_image (fun i => level (f.pos i)) nonempty
  obtain ⟨b,hb,c,hc,ne⟩ := Finset.one_lt_card.mp (H a ha)
  obtain ⟨mb,sb⟩ := Finset.mem_inter.mp hb
  obtain ⟨mc,sc⟩ := Finset.mem_inter.mp hc
  have straight := f.straight split cap priv (sub ha) mb mc ne (sat b sb) (sat c sc)
  have eb := level_adj (f.mem_mates.mp mb).2.2
  have ec := level_adj (f.mem_mates.mp mc).2.2
  have tb := top b sb
  have tc := top c sc
  simp only [level,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]
    at straight eb ec tb tc
  omega

end Fold
end SquareHP
