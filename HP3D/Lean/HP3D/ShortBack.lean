module

public import HP3D.ShortDonors

/-! A direct step between the two backward heads realizes three donor contacts for HH. Either head can also be used alone. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

theorem through {p q : ℤ} {w : Gaps} {plus : Bool} {i j l m n : ℕ}
    {A B C : Set Cell} {x y : Cell}
    (a : Wire A (pt 0 p 0) x i l) (b : Wire B x y (j-i) m)
    (c : Wire C y (pt 1 q 0) (Lower.span w-j) n)
    (d : i ≤ j) (e : j ≤ Lower.span w)
    (ab : ∀ r ∈ A, r ∈ B → r = x) (bc : ∀ r ∈ A ∪ B, r ∈ C → r = y)
    (sub : A ∪ B ∪ C ⊆ corridor p q plus) (cost : l+m+n ≤ 23) :
    Through w p q plus i j x y := by
  have v := stitch a b c ab bc
  rw [show i+(j-i)=j by omega,show j+(Lower.span w-j)=Lower.span w by omega] at v
  obtain ⟨v,t,u,s,g⟩ := v
  exact ⟨v,t.mono sub,u,s.mono cost,g⟩

theorem back_heads {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    {w : Gaps} (i : ℕ) (l : 2-p < i) (u : (i:ℤ)+1+2-q < Lower.span w) :
    Through w p q false i (i+1) (head 0 false) (head 1 false) := by
  have r : Wire {head 0 false,head 1 false} (head 0 false) (head 1 false)
      (i+1-i) 1 := by
    rw [show i+1-i=1 by omega]
    exact Wire.edge (head_edge _) (head_ne _)
  refine through (arm _ _ _ a i l) r
    (flip (arm 1 q false b _ (by simp only [rise,Bool.false_eq_true,ite_false]; omega)))
    (by omega) (by omega) ?_ ?_ ?_ (by decide)
  · rintro v h (g|g)
    · exact g
    have := (flank_pos h).1
    rw [Set.mem_singleton_iff.mp g] at this
    simp [head] at this
  · rintro v (h|h|h) e
    · have := (flank_pos h).1
      have := (flank_pos e).1
      omega
    · have := (flank_pos e).1
      rw [h] at this
      simp [head] at this
    exact Set.mem_singleton_iff.mp h
  intro v h
  simp only [flank,top,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_ofPred] at h
  rcases h with ((h|h)|(h|h))|(h|h)
  all_goals try subst v
  all_goals simp [head,sign,corridor,Allowed] at *
  all_goals omega

theorem hh_back {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    {w : Gaps} {i : ℕ} (l : 2-p < i) (u : (i:ℤ)+1+2-q < Lower.span w)
    (r : Inside w i) (s : Inside w (i+1)) (extra : Bool) :
    Earn w p q false extra (3+extra.toNat) := by
  obtain ⟨v,t,f,g,x,y⟩ := back_heads a b (w:=w) i l u
  refine ⟨v,t,f,g,selectedSites false,(short_counts extra).2.2.1.ge,?_⟩
  intro z e
  simp only [selectedSites,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact ⟨i,r,congrArg site x⟩
  exact ⟨i+1,s,congrArg site y⟩

end Face

end HP3D.Profile.Runs.Returns
