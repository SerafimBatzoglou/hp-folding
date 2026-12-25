module

public import SquareFold.BlockOrder

/-! Split the X arm at a unit head. Every isolated site with the
specified owner lies between the same two consecutive blocks. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP

variable {s t R : Finset ℤ} {u v x y : ℤ}

structure Gap (s R : Finset ℤ) (u : ℤ) : Prop where
  head : u ∈ heads s
  owner : ∀ y ∈ R, predecessor (heads s) y = u
  space : ∀ y ∈ R, ∀ x ∈ s, y ≠ x ∧ y ≠ x+1 ∧ y+1 ≠ x

theorem actual_gap {w : Word} {rev : Bool} {A B : Finset (Idx w)}
    (d : Disjoint A B) (m : u ∈ armA rev A) :
    Gap (X rev A) (X rev (partY rev A B u)) u := by
  refine ⟨m,?_,?_⟩
  · intro y hy
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp h).2
  intro y hy x hx
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp hx
  have neq : coord rev i ≠ coord rev j := fun eq =>
    Finset.disjoint_left.mp d k ((coord_inj rev eq) ▸ partY_sub h)
  have no : ¬ Along i j := fun e =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 ⟨j,k,e⟩
  refine ⟨neq,?_⟩
  unfold Along at no
  cases rev <;> simp [coord] <;> omega

def early (s : Finset ℤ) (u v : ℤ) := keep s ((heads s).filter (fun x => ¬ lt (u+1) x v))
def late (s : Finset ℤ) (u v : ℤ) := keep s ((heads s).filter (fun x => lt (u+1) x v))

theorem early_units (s : Finset ℤ) (u v : ℤ) :
    count (early s u v) + slot (heads s) (u+1) v = count s := by
  unfold early slot
  rw [← card_heads,keep_heads (Finset.filter_subset _ _),add_comm,
    Finset.card_filter_add_card_filter_not,card_heads]

theorem late_units (s : Finset ℤ) (u v : ℤ) :
    count (late s u v) = slot (heads s) (u+1) v := by
  unfold late slot
  rw [← card_heads,keep_heads (Finset.filter_subset _ _)]

theorem both_sites (s : Finset ℤ) (u v : ℤ) :
    (early s u v).card + (late s u v).card = s.card := by
  have e : early s u v = s.filter (fun x => ¬ lt (u+1) (rep s x) v) := by
    ext x
    simp only [early,keep,Finset.mem_filter]
    exact and_congr_right fun h => and_iff_right (rep_mem h)
  have l : late s u v = s.filter (fun x => lt (u+1) (rep s x) v) := by
    ext x
    simp only [late,keep,Finset.mem_filter]
    exact and_congr_right fun h => and_iff_right (rep_mem h)
  rw [e,l,add_comm,Finset.card_filter_add_card_filter_not]

theorem Gap.read (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ heads s) (m : y ∈ R) (k : x ∈ s) :
    lt v x y ↔ ¬ lt (u+1) (rep s x) v := by
  have b := rep_mem k
  have p := g.space y m
  rw [← after_owner g.head a b (g.owner y m) (p _ (head_mem b)).1 (p _ (head_mem a)).1
    (p _ (head_mem g.head)).1]
  rcases (rep_eq b).mp rfl with e|⟨d,e⟩
  · exact iff_of_eq (congrArg (fun z => lt v z y) e)
  exact (show lt v x y ↔ lt v (rep s x+2) y by
    exact iff_of_eq (congrArg (fun z => lt v z y) e)).trans
    (pair_order h d a (p _ (start d)).2.1 (p _ (finish d)).1)

theorem Gap.early_lt (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ heads s) (k : x ∈ early s u v) (m : y ∈ R) : lt v x y :=
  (g.read h a m (Finset.mem_filter.mp k).1).mpr
    (Finset.mem_filter.mp (Finset.mem_filter.mp k).2).2

theorem Gap.lt_late (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ heads s) (k : x ∈ late s u v) (m : y ∈ R) : lt v y x := by
  have i := (Finset.mem_filter.mp k).1
  apply (flip (g.space y m x i).1.symm).mp
  exact fun p => (g.read h a m i).mp p (Finset.mem_filter.mp (Finset.mem_filter.mp k).2).2

end SquareFold.Units.Arc
