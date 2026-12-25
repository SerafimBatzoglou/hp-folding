module

public import SquareFold.ArcBinOrder
public import SquareFold.BinMinimum

/-! The two-bin bound when Y has eighteen doubles and one singleton. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u v : ℤ}

theorem bin_groups (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D)
    (i : u ∈ armA rev A) (j : v ∈ armA rev A) (ne : u ≠ v)
    (m : B.card < outY rev A B u + 2*(mids rev B).card)
    (h : B.card < outY rev A B v + 2*(mids rev B).card) :
    ∃ U V P Q a c, Frame (Sites.board rev D) U V u ∧
      Cluster U V P a ∧ Cluster U V Q c ∧ Before P Q ∧
      U.card = units A ∧ V.card = (mids rev B).card ∧
      outY rev A B u + 2*V.card ≤ B.card + 2*P.card ∧
      outY rev A B v + 2*V.card ≤ B.card + 2*Q.card ∧
      outY rev A B u + outY rev A B v + 2*V.card ≤ B.card + 2*(P.card+Q.card) := by
  let b := Sites.board rev D
  let U := X rev (centers A)
  let V := mids rev B
  let S := X rev (partY rev A B u)
  let R := X rev (partY rev A B v)
  have p : Frame b U V (start w rev) := physical s d l r rev
  obtain ⟨_,left,_⟩ := s
  have even := evenSpace_X left rev
  have g : Arc.Gap (X rev A) S u := Arc.actual_gap d i
  have k : Arc.Gap (X rev A) R v := Arc.actual_gap d j
  have dis : Disjoint S R := Finset.disjoint_left.mpr fun _ a c =>
    ne ((g.owner _ a).symm.trans (k.owner _ c))
  have ns : S.card = outY rev A B u := X_card _ _
  have nr : R.card = outY rev A B v := X_card _ _
  have nx : U.card = units A := by unfold U; rw [X_card,center_card]
  have ny : V.card = (mids rev B).card := rfl
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have sr : S ⊆ X rev B := Finset.image_mono _ partY_sub
  have rr : R ⊆ X rev B := Finset.image_mono _ partY_sub
  have f1 := reps_card p.right e sr
  have f2 := reps_card p.right e rr
  have f3 := reps_card p.right e (Finset.union_subset sr rr)
  rw [Finset.card_union_of_disjoint dis,reps_union] at f3
  have := Finset.card_union_le (reps V S) (reps V R)
  have bsize : (X rev B).card = B.card := X_card _ _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  have ca : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have cb : (turn b (reps V R) u).card = (reps V R).card :=
    p.right.roll_card b.pos reps_sub _
  obtain ⟨a,ha⟩ := p.cluster g even us i (Finset.card_pos.mp (by omega))
  obtain ⟨c,hc⟩ := p.cluster k even us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem g.head)
  have c0 := inside (head_mem k.head)
  have order := p.bin_order g k ne ⟨c0.1.le,c0.2⟩
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  exact ⟨_,_,_,_,_,_,fr,ha,hc,order,x.trans nx,y.trans ny,by omega,by omega,by omega⟩

theorem bin_forbid (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Short (Sites.board rev D))
    (mx : 34 ≤ units A) (my : (mids rev B).card = 18) (one : B.card = 37)
    (i : u ∈ armA rev A) (j : v ∈ armA rev A) (ne : u ≠ v)
    (m : 9 ≤ outY rev A B u) (h : 9 ≤ outY rev A B v)
    (sum : 20 ≤ outY rev A B u + outY rev A B v) : False := by
  obtain ⟨_,_,_,_,_,_,fr,ha,hc,order,x,y,f1,f2,f3⟩ :=
    bin_groups s d l r i j ne (by omega) (by omega)
  exact fr.forbid z (by omega) (by omega) ha hc order (by omega) (by omega) (by omega)

theorem physical_pair (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Short (Sites.board rev D))
    (mx : 34 ≤ units A) (my : (mids rev B).card = 18) (one : B.card = 37)
    {c : ℤ} (parts : Parts (lengthsY rev A B) c) (cap : c ≤ 11) :
    PairLimit (lengthsY rev A B) 19 := by
  rw [PairLimit,lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro u i v j n
  have l1 := parts.cap _ (List.mem_map_of_mem i)
  have l2 := parts.cap _ (List.mem_map_of_mem j)
  rw [Finset.mem_sort] at i j
  by_contra! no
  exact bin_forbid s d l r z mx my one (Finset.mem_filter.mp i).1 (Finset.mem_filter.mp j).1 n
    (by omega) (by omega) (by omega)

end SquareFold.Swing.Arcs
