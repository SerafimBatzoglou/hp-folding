module

public import SquareFold.CutChoice
public import SquareFold.CutLayouts
public import SquareFold.DirectedPaid
public import SquareFold.MixedPaid
public import SquareFold.PriorPaid

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Directed
open SquareHP Alignment Alignment.Match
open Sites (Board)
open Drawing.Opening (loss)
open Replay (Feed total)

variable {w : Word} {b : Board w} {D E d u c : ℤ} {x y : Offer} {f : Feed} {M : ℤ → Prop}

theorem History.finish_up (p : History b x c) :
    ∃ f : Slim w, c-loss (inner b.n x) ≤ 2*(paid f b.sites:ℤ)+1 := by
  obtain ⟨_,_,h,_,v⟩ := p
  obtain ⟨f,l⟩ := h.bound_up
  exact ⟨f,by omega⟩

end SquareFold.Directed

namespace SquareFold.Mixed
open SquareHP Alignment Alignment.Match
open Sites (Board)
open SquareFold.Directed (GapCode trailing Marks Strand FeedStep side lastL extraL extraR
  leadL leadR transfer_left transfer_right strand_of_gap widths room_eq extras firstFeed first_ok)
open Drawing.Opening (loss)
open Replay (Feed total)

variable {w : Word} {b : Board w} {D E c : ℤ} {x y : Offer} {f : Feed} {old : Bool}

theorem History.finish_up (p : History b x c) :
    ∃ f : Slim w, c-loss (inner b.n x) ≤ 2*(paid f b.sites:ℤ)+1 := by
  obtain ⟨_,_,h,_,_,v⟩ := p
  obtain ⟨f,l⟩ := h.bound_up
  exact ⟨f,by omega⟩

end SquareFold.Mixed

namespace SquareFold.Prior
open SquareHP Alignment
open SquareFold.Directed (lastL)
open Drawing.Opening (loss)
open Sites (Board)
open Replay (total)

variable {w : Word} {b : Board w} {g : Gains} {x y : Offer} {c : ℤ}

theorem History.finish_up (p : History b x c) :
    ∃ f : Slim w, c ≤ 2*(paid f b.sites:ℤ)+1 := by
  obtain ⟨_,_,h,_,_,v⟩ := p
  obtain ⟨f,l⟩ := h.bound_up
  exact ⟨f,by omega⟩

end SquareFold.Prior

namespace SquareFold.Directed
open SquareHP Alignment
open Sites (Board)
open Drawing.Opening (loss)

variable {w : Word} {b : Board w} {x : Offer} {L : List Offer} {c : ℤ}

theorem pay_list_up (a : Drawable b.n L) (h : ∀ m ∈ L, Marks b m) :
    ∃ f : Slim w, bill b.n L ≤ 2*(paid f b.sites:ℤ)+1 := by
  cases L with
  | nil => exact ⟨Slim.blank w,by rw [bill]; omega⟩
  | cons x L =>
    have u := History.first (h x (by simp)) (a.shape x (by simp)) (a.clear x (by simp))
      (a.opening x (by simp))
    obtain ⟨f,v⟩ := (u.extend h a.chain a.order a.clear).finish_up
    refine ⟨f,?_⟩
    rw [bill,show tally (x::L) Match.charge=x.charge+tally L Match.charge from rfl]
    omega

theorem pay_winner_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, bill (Sites.period w) (winningList w c) ≤
      2*(paid f (selected w c):ℤ)+1 := by
  obtain ⟨a,h⟩ := winningList_ok w c
  exact pay_list_up (b := Sites.board false (selected w c)) a (fun m i => marks_selected (h m i))

end SquareFold.Directed

namespace SquareFold.Mixed
open SquareFold.Directed (Marks)
open SquareHP Alignment
open Sites (Board)
open Drawing.Opening (loss)

variable {w : Word} {b : Board w} {x : Offer} {L : List Offer} {c : ℤ}

theorem pay_list_up (a : Drawable b.n L) (h : ∀ m ∈ L, Marks b m) :
    ∃ f : Slim w, bill b.n L ≤ 2*(paid f b.sites:ℤ)+1 := by
  cases L with
  | nil => exact ⟨Slim.blank w,by rw [bill]; omega⟩
  | cons x L =>
    have u := History.first (h x (by simp)) (a.shape x (by simp)) (a.clear x (by simp))
      (a.opening x (by simp))
    obtain ⟨f,v⟩ := (u.extend h a.opening a.chain a.order a.clear).finish_up
    refine ⟨f,?_⟩
    rw [bill,show tally (x::L) Match.charge=x.charge+tally L Match.charge from rfl]
    omega

end SquareFold.Mixed

namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match
open Sites (Board)

variable {w : Word} {b : Board w} {g : Gains} {x : Offer} {c : ℤ} {L : List Offer}

theorem History.pay_tail_up (p : History b x c) (k : ∀ y ∈ x::L, Placed b g y)
    (a : (x::L).IsChain (Follows b.n g)) (q : (x::L).IsChain (nested b.n)) :
    ∃ f : Slim w, c+tally L (net g) ≤ 2*(paid f b.sites:ℤ)+1 := by
  induction L generalizing x c with
  | nil => simpa [tally] using p.finish_up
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
      obtain ⟨f,r⟩ := p.finish_up
      exact ⟨f,by simp only [tally,List.map_nil,List.sum_nil]; omega⟩
    | cons z R =>
      exact (pos (before (List.isChain_cons_cons.mp d).1 (List.isChain_cons_cons.mp t).1
        (k z (by simp)))).elim

theorem pay_nested_up (k : ∀ y ∈ L, Placed b g y) (a : L.IsChain (Follows b.n g))
    (q : L.IsChain (nested b.n)) :
    ∃ f : Slim w, tally L (net g) ≤ 2*(paid f b.sites:ℤ)+1 := by
  induction L with
  | nil => exact ⟨Slim.blank w,by simp [tally]; omega⟩
  | cons x L ih =>
    have h := k x (by simp)
    rw [show tally (x::L) (net g)=net g x+tally L (net g) from rfl]
    by_cases openable : 0 < outside b.n g x ∧ 0 < inner b.n x
    · exact (History.first h openable.1 openable.2).pay_tail_up k a q
    have s := h.toPrice.skip (by omega)
    obtain ⟨f,r⟩ := ih (fun m i => k m (List.mem_cons_of_mem _ i)) a.tail q.tail
    exact ⟨f,by omega⟩

theorem pay_circle_up (k : ∀ y ∈ L, Placed b g y) (a : onCircle (Follows b.n g) L)
    (u : oneTurn left L) (v : oneTurn right L) :
    ∃ f : Slim w, tally L (net g) ≤ 2*(2*(paid f b.sites:ℤ)+1) := by
  have pay (i : Bool) : ∃ f : Slim w, tally (arcPart L i) (net g) ≤ 2*(paid f b.sites:ℤ)+1 :=
    pay_nested_up (fun _ m => k _ (part_mem m)) (part_chain a i) (part_nested b.n u v i)
  obtain ⟨l,hl⟩ := pay false
  obtain ⟨r,hr⟩ := pay true
  rw [tally_perm (parts_rotated L false).perm,tally_append,Bool.not_false]
  by_cases s : paid l b.sites ≤ paid r b.sites
  · exact ⟨r,by omega⟩
  exact ⟨l,by omega⟩

theorem physical_circle_up {A B : Finset (Idx w)} (s : Sides A B)
    (k : ∀ y ∈ L, Physical A B g y) (a : onCircle (Follows (Sites.period w) g) L)
    (u : oneTurn left L) (v : oneTurn right L) :
    ∃ f : Slim w, tally L (net g) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  pay_circle_up (b := Sites.board false (A ∪ B)) (fun y e => (k y e).placed s) a u v

end SquareFold.Prior

namespace SquareFold.Drawing
open SquareHP SquareFold.Units

variable {w : Word} {t : Finset (Idx w)} {marked : Bool} {charge : ℤ}

theorem Placement.fold_up (p : Placement t marked charge) :
    ∃ f : Slim w, charge ≤ 2*max 2 (paid f t:ℤ)+1 := by
  obtain ⟨f,h⟩ := p.layout.bound_up p.schedule p.single
  exact ⟨f,p.covers.trans h⟩

variable (c : ℕ) (rev : Bool) (a b : Finset (Idx w))

theorem common_fold_up (h : Placed c rev a b) :
    ∃ f : Slim w, ∀ k, runPrice rev a b (Slim.score c f) k := by
  let choices := Finset.univ (α := Bool) ×ˢ Cuts.cuts (armA rev a) (armB rev b)
  by_cases yes : choices.Nonempty
  · obtain ⟨i,hi,best⟩ := Finset.exists_max_image choices (bill rev a b) yes
    have top : ∃ f : Slim w, bill rev a b i ≤ 2*Slim.score c f+1 := by
      by_cases high : 5 < bill rev a b i
      · obtain ⟨p⟩ := h i hi high
        obtain ⟨f,q⟩ := p.fold_up
        exact ⟨Slim.restore rev f,by rwa [Slim.score,Slim.restore_paid]⟩
      exact ⟨Slim.blank w,by unfold Slim.score; omega⟩
    obtain ⟨f,hf⟩ := top
    exact ⟨f,fun k j hj => (best (k,j) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _,hj⟩)).trans hf⟩
  exact ⟨Slim.blank w,fun k j hj => (yes ⟨(k,j),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,hj⟩⟩).elim⟩

end SquareFold.Drawing

namespace SquareFold
open SquareHP SquareFold.Units

theorem insertion_exists_up {w : Word} {c : ℕ} (h : HasPlacements w c) :
    ∃ f : Slim w, let r := arms w c
                  ∀ k, runPrice (preferred r.1 r.2) r.1 r.2 (Slim.score c f) k :=
  Drawing.common_fold_up c _ _ _ h

end SquareFold

namespace SquareFold.Sites
open SquareHP SquareFold.Units

variable {w : Word} {b : Board w} {s t : Finset ℤ}

theorem simultaneous_up (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Slim w, let r := arms w c
                  ∀ m, runPrice rev r.1 r.2 (Slim.score c f) m :=
  Drawing.common_fold_up c _ _ _ (placements w c rev)

end SquareFold.Sites

namespace SquareFold
open SquareHP SquareFold.Units

theorem insertion_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, let r := arms w c
                  ∀ m, runPrice (preferred r.1 r.2) r.1 r.2 (Slim.score c f) m :=
  insertion_exists_up (hasPlacements w c)

end SquareFold
