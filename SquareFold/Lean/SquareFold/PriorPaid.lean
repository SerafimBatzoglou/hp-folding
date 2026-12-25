module

public import SquareFold.PriorHistory

/-! Finish a nested list, allowing either overlap. The two
original arcs of a cyclic alignment suffice after restoration. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match
open Sites (Board)

variable {w : Word} {b : Board w} {g : Gains} {x : Offer} {c : ℤ} {L : List Offer}

theorem History.pay_tail (p : History b x c) (k : ∀ y ∈ x::L, Placed b g y)
    (a : (x::L).IsChain (Follows b.n g)) (q : (x::L).IsChain (nested b.n)) :
    ∃ f : Fold w, c+tally L (net g) ≤ 2*(paid f b.sites:ℤ)+1 := by
  induction L generalizing x c with
  | nil => simpa [tally] using p.finish
  | cons y L ih =>
    obtain ⟨a,d⟩ := List.isChain_cons_cons.mp a
    obtain ⟨q,t⟩ := List.isChain_cons_cons.mp q
    have l := k y (by simp)
    rw [show tally (y::L) (net g)=net g y+tally L (net g) from rfl,← add_assoc]
    by_cases pos : 0 < inner b.n y
    · exact ih (p.next (k x (by simp)) l a q pos)
        (fun m i => k m (List.mem_cons_of_mem _ i)) d t
    have e := l.toPrice.skip (Or.inr (le_of_not_gt pos))
    cases L with
    | nil =>
      obtain ⟨f,r⟩ := p.finish
      exact ⟨f,by simp only [tally,List.map_nil,List.sum_nil]; omega⟩
    | cons z R =>
      exact (pos (before (List.isChain_cons_cons.mp d).1 (List.isChain_cons_cons.mp t).1
        (k z (by simp)))).elim

theorem pay_nested (k : ∀ y ∈ L, Placed b g y) (a : L.IsChain (Follows b.n g))
    (q : L.IsChain (nested b.n)) :
    ∃ f : Fold w, tally L (net g) ≤ 2*(paid f b.sites:ℤ)+1 := by
  induction L with
  | nil => exact ⟨line w,by simp [tally]; omega⟩
  | cons x L ih =>
    have h := k x (by simp)
    rw [show tally (x::L) (net g)=net g x+tally L (net g) from rfl]
    by_cases openable : 0 < outside b.n g x ∧ 0 < inner b.n x
    · exact (History.first h openable.1 openable.2).pay_tail k a q
    have s := h.toPrice.skip (by omega)
    obtain ⟨f,r⟩ := ih (fun m i => k m (List.mem_cons_of_mem _ i)) a.tail q.tail
    exact ⟨f,by omega⟩

theorem pay_circle (k : ∀ y ∈ L, Placed b g y) (a : onCircle (Follows b.n g) L)
    (u : oneTurn left L) (v : oneTurn right L) :
    ∃ f : Fold w, tally L (net g) ≤ 2*(2*(paid f b.sites:ℤ)+1) := by
  have pay (i : Bool) : ∃ f : Fold w, tally (arcPart L i) (net g) ≤ 2*(paid f b.sites:ℤ)+1 :=
    pay_nested (fun _ m => k _ (part_mem m)) (part_chain a i) (part_nested b.n u v i)
  obtain ⟨l,hl⟩ := pay false
  obtain ⟨r,hr⟩ := pay true
  rw [tally_perm (parts_rotated L false).perm,tally_append,Bool.not_false]
  by_cases s : paid l b.sites ≤ paid r b.sites
  · exact ⟨r,by omega⟩
  exact ⟨l,by omega⟩

theorem physical_circle {A B : Finset (Idx w)} (s : Sides A B)
    (k : ∀ y ∈ L, Physical A B g y) (a : onCircle (Follows (Sites.period w) g) L)
    (u : oneTurn left L) (v : oneTurn right L) :
    ∃ f : Fold w, tally L (net g) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  pay_circle (b := Sites.board false (A ∪ B)) (fun y e => (k y e).placed s) a u v

end SquareFold.Prior
