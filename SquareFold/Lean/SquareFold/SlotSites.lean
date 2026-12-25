module

public import SquareFold.SwingWitness
public import SquareFold.Omissions

/-! Isolated omissions and the cut just before the endpoint
of a specified Y unit. All midpoints precede the chosen X bin. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {u x y : ℤ}

def lost (A B : Finset (Idx w)) : ℤ := (isolated A B \ centers A).card

theorem lost_bound (rev : Bool) (A B : Finset (Idx w)) :
    let p := matrix (X rev A) (Y rev B)
    let q := population A B rev
    let x := (A.card:ℤ)-units A
    lost A B ≤ min (x-p.g) (x-(q-(p.A+p.n)+1)/2) := by
  intro p q x
  have i := (omitted_directed rev A B)
  have j := omitted_count A B
  have k := (free_centers A B).1
  have g := (degree_one rev A B).2
  change p.A+p.n+(edges A B).card+(isolated B A).card = q+B.card at g
  unfold lost
  change max p.f p.g ≤ _ ∧ _ at i
  unfold omitLimit at k
  unfold x
  omega

theorem free_total (rev : Bool) (A B : Finset (Idx w)) :
    ((free rev A B).card:ℤ)+lost A B = (isolated A B).card := by
  rw [free,X_card,Finset.inter_comm,lost]
  have := Finset.card_sdiff_add_card_inter (isolated A B) (centers A)
  omega

theorem before_bin (d : Disjoint A B) (h : u ∈ armB rev B)
    (p : x ∈ X rev (partX rev A B u)) (m : y ∈ mids rev B) :
    roll (Sites.period w) (u-1) y < roll (Sites.period w) (u-1) x := by
  obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨b,c⟩ := Finset.mem_filter.mp a
  have hx : coord rev v ∈ X rev (isolated A B) := Finset.mem_image_of_mem _ b
  have sx := Arc.sep_coord d hx (label_site h)
  have sy := Arc.sep_coord d hx (mid_endpoints m).2.1
  have ny : -1-coord rev v ∉ heads (Y rev B) := by
    intro e
    have j : coord rev v ∈ X rev B := by simpa using reflected.mp (head_mem e)
    exact (Arc.sep_coord d hx j).1 rfl
  unfold ownerX at c
  have k := reflected.mp (mid_endpoints m).2.2
  have i := reflected.mp h
  have ord : -1-u = -1-(y+1) ∨
      Arc.between (-1-u) (-1-coord rev v) (-1-(y+1)) :=
    or_iff_not_imp_left.mpr (Arc.next_order i k (by omega) ny)
  have := same_room hx (mid_endpoints m).2.1
  unfold Arc.between at ord
  unfold roll
  split_ifs <;> omega

theorem disjoint_roll (s : Alignment.Sides A B) (d : Disjoint A B) (rev : Bool) (u : ℤ) :
    Disjoint ((free rev A B).image (roll (Sites.period w) u))
      ((mids rev B).image (roll (Sites.period w) u)) := by
  rw [Finset.disjoint_left]
  intro z a b
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨y,j,e⟩ := Finset.mem_image.mp b
  have := cross_gap s d h j
  unfold roll at e
  split_ifs at e <;> omega

end SquareFold.Swing
