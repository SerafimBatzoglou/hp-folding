module

public import SquareFold.MixedSpan
public import SquareFold.ArcBinOrder

/-! The represented references of one isolated group lie together
with respect to all center coordinates. Two groups have disjoint
ordered spans when the cut is at the first owner. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {P x y t u z : ℤ}
    {U V T S R : Finset ℤ}

def Within (P t : ℤ) (U : Finset ℤ) := ∀ x ∈ U, t ≤ x ∧ x < t + P

theorem Within.fits (h : Within P t U) (r : t ≤ u ∧ u < t+P) : Fits P u U := by
  intro x i
  have := h x i
  omega

theorem within_centers (s : U ⊆ X rev (centers A)) : Within (Sites.period w) (start w rev) U :=
  fun _ i => ⟨(inside (s i)).1.le,(inside (s i)).2⟩

theorem within_tokens (s : V ⊆ tokens rev B) : Within (Sites.period w) (start w rev) V := by
  intro y m
  have h := first_site (s m)
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  cases rev <;> simp only [Arcs.start,coord,Sites.period,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem lift_lt (hx : t ≤ x ∧ x < t + P) (hy : t ≤ y ∧ y < t + P) :
    lift P u x < lift P u y ↔ Arc.lt u x y := by
  unfold lift roll Arc.lt
  split_ifs <;> omega

theorem rep_order (vu : Within P t V) (g : Arc.Gap T S z) (even : EvenSpace T)
    (a : u ∈ heads T) (k : x ∈ T) (hx : t ≤ x ∧ x < t+P) (i : y ∈ reps V S) :
    lift P u x < lift P u y ↔ ¬ Arc.lt (z+1) (rep T x) u := by
  obtain ⟨r,m,_,f⟩ := near_rep g i
  rw [lift_lt hx (vu _ (reps_sub i)),← g.read even a m k]
  have := f _ k
  have := f _ (head_mem a)
  have := g.space _ m _ k
  have := g.space _ m _ (head_mem a)
  unfold Arc.lt
  omega

theorem vacant (cu : Within P t U) (vu : Within P t V) (g : Arc.Gap T S z)
    (even : EvenSpace T) (sub : U ⊆ T) (a : u ∈ heads T) :
    Vacant (U.image (lift P u)) ((reps V S).image (lift P u)) := by
  intro l i r j x m
  obtain ⟨l,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨r,k,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp m
  have hx := cu _ b
  have hr := vu _ (reps_sub k)
  have e := (rep_order vu g even a (sub b) hx h).trans
    (rep_order vu g even a (sub b) hx k).symm
  obtain ⟨_,_,_,sep⟩ := near_rep g k
  have ne := (sep x (sub b)).2
  have u' : lift P u x ≠ lift P u r := by unfold lift roll; split_ifs <;> omega
  omega

theorem ordered (vu : Within P t V) (g : Arc.Gap T S u) (h : Arc.Gap T R z)
    (ne : u ≠ z) (hz : t ≤ z ∧ z < t+P) :
    Before ((reps V S).image (lift P u)) ((reps V R).image (lift P u)) := by
  intro x i y j
  obtain ⟨r,m,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨s,k,rfl⟩ := Finset.mem_image.mp j
  apply lt_trans (b := lift P u z)
  · rw [lift_lt (vu _ (reps_sub m)) hz]
    obtain ⟨y,l,_,f⟩ := near_rep g m
    have dy : y ∉ heads T := fun a => (g.space _ l _ (head_mem a)).1 rfl
    have o := Arc.next_order g.head h.head (g.owner _ l) dy ne
    have := f _ (head_mem g.head)
    have := f _ (head_mem h.head)
    unfold Arc.between at o
    unfold Arc.lt
    omega
  rw [lift_lt hz (vu _ (reps_sub k))]
  obtain ⟨y,l,_,f⟩ := near_rep h k
  have dy : y ∉ heads T := fun a => (h.space _ l _ (head_mem a)).1 rfl
  have o := Arc.next_order h.head g.head (h.owner _ l) dy ne.symm
  have := f _ (head_mem g.head)
  have := f _ (head_mem h.head)
  unfold Arc.between at o
  unfold Arc.lt
  omega

end SquareFold.Mixed
