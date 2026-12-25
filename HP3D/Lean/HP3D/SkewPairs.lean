module

public import HP3D.SkewAcross

/-! Every pair counted by the bit recurrence gives a distinct edge in the induced graph of missing sites, at separation one or two. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem absent (l : List Bool) (z X : ℤ) : site (foot z X 1) ∉ mask l z (X+1) := by
  intro h
  obtain ⟨j,_,_,g⟩ := mem_mask.mp h
  have := (inject g).1
  omega

theorem mask_count (l : List Bool) (z X : ℤ) : (mask l z X).card=holes l := by
  induction l generalizing X with
  | nil => simp [mask_nil,holes]
  | cons p l ih =>
    cases p <;> simp [mask_cons,holes_cons,absent,ih,add_comm]

theorem local_pairs (a : Bool) (l : List Bool) :
    pairs (a::l) = pairs l + if a then holes (l.take 2) else 0 := by
  have hn : holes []=0 := rfl
  rcases l with _|⟨b,_|⟨c,l⟩⟩ <;>
    cases a <;> simp [pairs,near,far,holes_cons,hn,List.take_succ_cons]
  omega

theorem local_bound (l : List Bool) (z X : ℤ) :
    holes (l.take 2) ≤ links {site (foot z X 1)} (mask l z (X+1)) := by
  rw [← mask_count _ z (X+1),links,sum_singleton]
  apply card_le_card
  intro x h
  obtain ⟨i,g,k,rfl⟩ := mem_mask.mp h
  rw [List.length_take] at g
  rw [List.getElem?_take,ite_eq_left (show i < 2 by omega)] at k
  refine mem_inter.mpr ⟨mem_star.mpr ?_,mem_mask.mpr ⟨i,by omega,k,rfl⟩⟩
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · simpa using (show Adj _ _ from neighbor z X 1)
  rw [show X+1+((1:ℕ):ℤ)=X+2 by omega]
  exact skip ..

theorem within (l : List Bool) (z X : ℤ) :
    2*pairs l ≤ volume (mask l z X) := by
  induction l generalizing X with
  | nil => simp [pairs,near,far]
  | cons a l ih =>
    have := ih (X+1)
    rw [local_pairs,mask_cons]
    cases a
    · simpa
    rw [ite_eq_left rfl,ite_eq_left rfl,volume_union (disjoint_singleton_left.mpr (absent l z X))]
    have := local_bound l z X
    omega

end HP3D.Profile.Runs.Skew
