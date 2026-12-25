module

public import SquareFold.Selection
public import SquareFold.ReverseUnits
public import SquareFold.AsReading

/-! The directed matrices for two selections in a linear HP word.
All coordinates are actual indices or affine reflections of them.
No wraparound edge is counted. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

variable {w : Word} {s t : Finset (Idx w)} {rev : Bool}

def coord (rev : Bool) (x : Idx w) : ℤ := if rev then -(x.val:ℤ) else x.val

def X (rev : Bool) (s : Finset (Idx w)) := s.image (coord rev)
def Y (rev : Bool) (t : Finset (Idx w)) := reflect (-1) (X rev t)
def units (s : Finset (Idx w)) := count (X false s)

theorem coord_inj (rev : Bool) : Function.Injective (coord (w := w) rev) := by
  intro x y h
  apply Fin.ext
  unfold coord at h
  split at h <;> omega

theorem X_card (rev : Bool) (s : Finset (Idx w)) : (X rev s).card = s.card :=
  Finset.card_image_of_injective _ (coord_inj rev)

theorem Y_card (rev : Bool) (s : Finset (Idx w)) : (Y rev s).card = s.card := by
  rw [Y,reflect_card,X_card]

theorem X_count (rev : Bool) (s : Finset (Idx w)) : count (X rev s) = units s := by
  cases rev with
  | false => rfl
  | true =>
    have eq : X true s = reflect 0 (X false s) := by
      ext x
      simp only [reflected,X,Finset.mem_image,coord,Bool.false_eq_true,↓reduceIte]
      exact exists_congr fun i => and_congr_right fun _ => by omega
    rw [eq,reverse_count]
    rfl

theorem Y_count (rev : Bool) (s : Finset (Idx w)) : count (Y rev s) = units s := by
  rw [Y,reverse_count,X_count]

theorem limits (s : Finset (Idx w)) : s.card ≤ 2*units s ∧ units s ≤ s.card := by
  have h := cover (X false s)
  have e := pair_count (X false s)
  rw [X_card] at h e
  unfold units
  omega

def directedPairs (rev : Bool) (s t : Finset (Idx w)) :=
  (s ×ˢ t).filter fun p => coord rev p.2 + 1 = coord rev p.1

def edges (s t : Finset (Idx w)) := (s ×ˢ t).filter fun p => Along p.1 p.2

theorem directed_eq (rev : Bool) (s t : Finset (Idx w)) :
    (marks (X rev s) (Y rev t)).card = (directedPairs rev s t).card := by
  symm
  apply Finset.card_bij (fun p _ => coord rev p.1)
  · intro p hp
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp mem
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨_,a,rfl⟩,
      reflected.mpr (Finset.mem_image.mpr ⟨_,b,by omega⟩)⟩
  · intro p hp q hq e
    have := (Finset.mem_filter.mp hp).2
    have := (Finset.mem_filter.mp hq).2
    exact Prod.ext (coord_inj rev e) (coord_inj rev (by omega))
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (reflected.mp b)
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,
    by change coord rev j+1=coord rev i; omega⟩,rfl⟩

theorem edge_count (s t : Finset (Idx w)) :
    (marks (X false s) (Y false t)).card + (marks (X true s) (Y true t)).card =
      (edges s t).card := by
  have dis : Disjoint (directedPairs false s t) (directedPairs true s t) := by
    rw [Finset.disjoint_left]
    intro p a b
    simp only [directedPairs,Finset.mem_filter,coord,Bool.false_eq_true,↓reduceIte] at a b
    omega
  have eq : directedPairs false s t ∪ directedPairs true s t = edges s t := by
    ext p
    simp only [Finset.mem_union,directedPairs,edges,Finset.mem_filter,coord,
      Bool.false_eq_true,↓reduceIte,Along]
    by_cases mem : p ∈ s ×ˢ t <;> simp only [mem,true_and,false_and,or_self]
    omega
  rw [directed_eq,directed_eq,← Finset.card_union_of_disjoint dis,eq]

end SquareFold.Units
