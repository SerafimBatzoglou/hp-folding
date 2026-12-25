module

public import SquareFold.SiteInduction
public import SquareFold.Drawing

/-! For any word, direction and request, one fold covers the base
table simultaneously at every cut in both marking conventions. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units Drawing

variable (w : Word) (c : ℕ) (rev : Bool)

def baseBill (i : Bool × ℤ) :=
  let a := (arms w c).1
  let b := (arms w c).2
  ∑ p ∈ armA rev a ×ˢ armB rev b with Cuts.label (armA rev a) (armB rev b) p = i.2,
    tableBase rev a b i.1 p

def choices := Finset.univ (α := Bool) ×ˢ
  Cuts.cuts (armA rev (arms w c).1) (armB rev (arms w c).2)

theorem base (i : Bool × ℤ) (hi : 5 < baseBill w c rev i) :
    Nonempty (Placement (readSites rev (selected w c)) i.1 (baseBill w c rev i)) := by
  exact base_placement (b := board rev (selected w c)) (m := i.1) (k := i.2)
    (selected_frame w c rev) hi

theorem base_witness :
    ∃ f : Fold w, ∀ i ∈ choices w c rev, baseBill w c rev i ≤ 2*score c f+1 := by
  by_cases h : (choices w c rev).Nonempty
  · obtain ⟨i,_,best⟩ := Finset.exists_max_image _ (baseBill w c rev) h
    have e : ∃ f : Fold w, baseBill w c rev i ≤ 2*score c f+1 := by
      by_cases hi : 5 < baseBill w c rev i
      · obtain ⟨p⟩ := base w c rev i hi
        obtain ⟨f,hf⟩ := p.fold
        exact ⟨restoreWalk rev f,by rwa [score,restore_paid]⟩
      exact ⟨line w,by unfold score; omega⟩
    obtain ⟨f,u⟩ := e
    exact ⟨f,fun j hj => (best j hj).trans u⟩
  exact ⟨line w,fun j hj => (h ⟨j,hj⟩).elim⟩

def WithBlocks : Prop :=
  let a := (arms w c).1
  let b := (arms w c).2
  ∀ i ∈ choices w c rev, 5 < bill rev a b i → baseBill w c rev i < bill rev a b i →
    Nonempty (Placement (readSites rev (selected w c)) i.1 (bill rev a b i))

theorem placed_iff :
    Placed c rev (arms w c).1 (arms w c).2 ↔ WithBlocks w c rev := by
  refine ⟨fun z i hi r _ => z i hi r,?_⟩
  intro z i hi r
  by_cases l : baseBill w c rev i < bill rev (arms w c).1 (arms w c).2 i
  · exact z i hi r l
  obtain ⟨p⟩ := base w c rev i (lt_of_lt_of_le r (le_of_not_gt l))
  exact ⟨{p with covers := (le_of_not_gt l).trans p.covers}⟩

theorem insertion_of_blocks
    (h : WithBlocks w c (preferred (arms w c).1 (arms w c).2)) :
    ∃ f : Fold w, let r := arms w c
                  ∀ k, runPrice (preferred r.1 r.2) r.1 r.2 (score c f) k :=
  insertion_exists ((placed_iff w c _).mpr h)

end SquareFold.Sites
