module

public import FccHP.BridgeInterior

/-! Straight leads and ranked bridges produce a disjoint spacer
between every successive pair, in the original linear order. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}
variable {W : Fin (n+1) → Word} {S : ∀ i, Strand (W i)}

abbrev Gaps (S : ∀ i, Strand (W i)) (L : ℕ) :=
  ∀ i : Fin n, Insert L (S i.castSucc).finish (S i.succ).start

structure Apart (S : ∀ i, Strand (W i)) (F : Gaps S L) : Prop where
  strands : ∀ i j, i ≠ j → Disjoint (S i).walk.occupied (S j).walk.occupied
  inserts : ∀ i j, i ≠ j → Disjoint (F i).walk.occupied (F j).walk.occupied
  cross : ∀ i j, Disjoint (S i).walk.occupied (F j).walk.occupied

theorem Spread.gaps (h : Spread B S) (eq : (L:ℤ) = 100000*B) :
    ∃ F : Gaps S L, Apart S F := by
  have large := h.pos
  have each (i : Fin n) : ∃ F : Insert L (S i.castSucc).finish (S i.succ).start,
      ∀ x ∈ F.walk.occupied, ∃ y, cart y = x ∧ corridor h.outgoing h.incoming i y ∧
        y ≠ (S i.castSucc).finish ∧ y ≠ (S i.succ).start := by
    have path := h.leads.connect i
    rw [← eq] at path
    obtain ⟨_,v⟩ := path
    exact v.interior (by omega)
  choose F ok using each
  refine ⟨F,h.separate,?_,?_⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro x m g
    obtain ⟨y,rfl,my,_⟩ := ok i x m
    obtain ⟨z,e,mz,_⟩ := ok j _ g
    exact h.leads.disjoint ne my (cart_inj e ▸ mz)
  · intro i j
    apply Finset.disjoint_left.mpr
    intro x m g
    obtain ⟨y,rfl,c,left,right⟩ := ok j x g
    rcases local_side _ _ c (h.small m).inside with l|r
    · have low : (S j.castSucc).finish.1 ≤ y.1 := l.1
      exact left (Prod.ext (le_antisymm (h.high _ i _ m l.2.2) low) l.2.2)
    · have high : y.1 ≤ (S j.succ).start.1 := r.2.1
      exact right (Prod.ext (le_antisymm high (h.low _ i _ m r.2.2)) r.2.2)

end FccHP.Route
