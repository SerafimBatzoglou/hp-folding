module

public import SquareFold.ArcTerminal
public import SquareFold.SlotTail

/-! The physical X centers and Y double midpoints in either reading. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}

def start (w : Word) (rev : Bool) : ℤ := if rev then -(w.length:ℤ)-1 else -1

theorem inside {x : ℤ} (m : x ∈ X rev A) :
    start w rev < x ∧ x < start w rev + Sites.period w := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  cases rev <;> simp only [start,coord,Sites.period,Bool.false_eq_true,↓reduceIte] <;> omega

theorem physical (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (rev : Bool) :
    Frame (Sites.board rev D) (X rev (centers A)) (mids rev B) (start w rev) := by
  obtain ⟨a,_⟩ := groups l r rev
  have ret := tight_sites s d rev
  have side := s
  obtain ⟨_,k,_⟩ := side
  refine ⟨?_,fun _ i _ j => ret _ (Finset.mem_union_right _ i) _ (Finset.mem_union_right _ j),
    ⟨Finset.Subset.refl _,?_⟩,⟨Finset.Subset.refl _,a.2⟩,?_,fun _ m =>
      ⟨(inside m).1.le,(inside m).2⟩,?_⟩
  · intro x i y j lt
    have := evenSpace_X ((center_sub A).trans k) rev x i y j
    exact ⟨⟨s.spaced rev _ i _ j lt,by omega⟩,same_room i j⟩
  · intro x i
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact Sites.physical rev (l (center_sub A j))
  · intro x i y j
    have := s.distance i (Alignment.signed_flip (mid_endpoints j).1)
    omega
  intro x i
  have := inside (mid_endpoints i).1
  have := inside (mid_endpoints i).2.1
  change _ ∧ x < start w rev + Sites.period w
  omega

theorem physical_slot {top : ℕ} (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) top) (pos : 0 < top) (h : u ∈ armB rev B)
    (many : top+1 < (mids rev B).card) :
    ∃ x t, FirstSlot x (mids rev B).card t top ∧ x 0 = 0 ∧ x (mids rev B).card = units A ∧
      (outX rev A B u:ℤ) ≤ t + lost A B := by
  let b := Sites.board rev D
  let U := turn b (X rev (centers A)) (u-1)
  let V := turn b (mids rev B) (u-1)
  let S := turn b (free rev A B) (u-1)
  let R := finalGroup S V
  have p := physical s d l r rev
  have m := inside (label_site h)
  have q : Frame b U V (u-1) := p.rot (by omega) (by
    change _ < start w rev + Sites.period w
    omega)
  have sub : R ⊆ U := (show R ⊆ S from Finset.filter_subset _ _).trans
    (Finset.image_mono _ (Finset.image_mono _ Finset.inter_subset_left))
  have e : U.card = units A := by
    unfold U turn b
    rw [p.left.roll_card (Sites.board rev D).pos (Finset.Subset.refl _),X_card,center_card]
  have v : V.card = (mids rev B).card :=
    p.right.roll_card (Sites.board rev D).pos (Finset.Subset.refl _) _
  have clear : Clear b.n (free rev A B) (mids rev B) := fun _ i _ j => cross_gap s d i j
  have rc : Clear b.n R V := fun _ i => clear.roll_at (b := b) (u-1) _ (Finset.mem_filter.mp i).1
  obtain ⟨x,k,zero,last⟩ := q.slot_window z pos sub (fun _ j _ i => (Finset.mem_filter.mp i).2 _ j)
    rc (by omega)
  rw [v] at k last
  exact ⟨x,R.card,k,zero,last.trans e,bin_lower s d h⟩

theorem physical_peak (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Short (Sites.board rev D)) (h : u ∈ armB rev B)
    (many : 14 < (mids rev B).card) :
    ((mids rev B).card = 17 → 34 ≤ units A → (outX rev A B u:ℤ) ≤ 11+lost A B) ∧
    ((mids rev B).card = 18 → 33 ≤ units A → (outX rev A B u:ℤ) ≤ 9+lost A B) := by
  obtain ⟨x,t,k,zero,last,low⟩ := physical_slot s d l r z (by decide) h many
  constructor
  · intro eq big
    rw [eq] at k last
    have := k.seventeen (by omega)
    omega
  intro eq big
  rw [eq] at k last
  have := k.eighteen (by omega)
  omega

end SquareFold.Swing.Arcs
