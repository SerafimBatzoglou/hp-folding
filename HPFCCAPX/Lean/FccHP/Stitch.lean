module

public import FccHP.GapSystem

/-! Prepend one strand and one spacer to the already assembled tail. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}

structure Whole {W : Fin (n+1) → Word} (S : ∀ i, Strand (W i)) (F : Gaps S L)
    (g : Fold w) : Prop where
  pins : g.Pins (cart (S 0).start) (cart (S (Fin.last n)).finish)
  sub : ∀ i, (S i).walk.Subwalk g
  cover : ∀ x ∈ g.occupied, (∃ i, x ∈ (S i).walk.occupied) ∨ (∃ j, x ∈ (F j).walk.occupied)
  black : ∀ x ∈ g.black, ∃ i, x ∈ (S i).walk.black

variable {W : Fin (n+1+1) → Word} {S : ∀ i, Strand (W i)} {F : Gaps S L}

def suffix (S : ∀ i, Strand (W i)) (i : Fin (n+1)) := S i.succ
def rest (F : Gaps S L) : Gaps (suffix S) L := fun i => F i.succ

theorem Apart.rest (p : Apart S F) : Apart (suffix S) (Route.rest F) where
  strands i j ne := p.strands i.succ j.succ (Fin.succ_injective _ |>.ne ne)
  inserts i j ne := p.inserts i.succ j.succ (Fin.succ_injective _ |>.ne ne)
  cross i j := p.cross i.succ j.succ

theorem gap_empty {t : Site} (F : Fold (spacer L)) (m : t ∈ F.black) : False := by
  obtain ⟨i,b,_⟩ := Finset.mem_image.mp m
  rw [hs_spacer] at b
  exact Finset.notMem_empty _ b

theorem Whole.prepend {g : Fold w} (h : Whole (suffix S) (rest F) g) (sep : Apart S F) :
    ∃ f : Fold (W 0 ++ (spacer (L-1) ++ w)), Whole S F f := by
  have dg : Disjoint (F 0).walk.occupied g.occupied := by
    apply Finset.disjoint_left.mpr
    intro x m t
    rcases h.cover x t with ⟨i,l⟩|⟨i,l⟩
    · exact Finset.disjoint_left.mp (sep.cross i.succ 0) l m
    · exact Finset.disjoint_left.mp (sep.inserts 0 i.succ (Ne.symm (Fin.succ_ne_zero i))) m l
  obtain ⟨r,pin,p,q,occ,blk⟩ := Fold.combine (F 0).pins h.pins (F 0).toStart dg
  have dr : Disjoint (S 0).walk.occupied r.occupied := by
    apply Finset.disjoint_left.mpr
    intro x m t
    rw [occ] at t
    rcases Finset.mem_union.mp t with u|u
    · exact Finset.disjoint_left.mp (sep.cross 0 0) m u
    rcases h.cover x u with ⟨i,l⟩|⟨i,l⟩
    · exact Finset.disjoint_left.mp (sep.strands 0 i.succ (Ne.symm (Fin.succ_ne_zero i))) m l
    · exact Finset.disjoint_left.mp (sep.cross 0 i.succ) m l
  obtain ⟨f,ends,first,tail,allOcc,allBlk⟩ := Fold.combine (S 0).pins pin (F 0).fromEnd dr
  refine ⟨f,ends,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact ((h.sub i).trans q).trans tail
  · intro x m
    rw [allOcc,occ] at m
    rcases Finset.mem_union.mp m with a|a
    · exact .inl ⟨0,a⟩
    rcases Finset.mem_union.mp a with b|b
    · exact .inr ⟨0,b⟩
    rcases h.cover _ b with ⟨i,u⟩|⟨i,u⟩
    · exact .inl ⟨i.succ,u⟩
    · exact .inr ⟨i.succ,u⟩
  · intro x m
    rw [allBlk,blk] at m
    rcases Finset.mem_union.mp m with a|a
    · exact ⟨0,a⟩
    obtain ⟨i,u⟩ := h.black _ ((Finset.mem_union.mp a).resolve_left (gap_empty _))
    exact ⟨i.succ,u⟩

end FccHP.Route
