module

public import SquareFold.Perimeter

/-! Section 3.3. From a subset of actual H sites to an ordered color
word with positive gaps. The seam counts the added P sites. -/
@[expose] public section
namespace SquareFold.Circle
open SquareHP

variable {w : Word} {n : ℕ}

/-- Both paddings used by the paper give even length. -/
def period (w : Word) := w.length + 2 + w.length%2

theorem even_period (w : Word) : period w % 2 = 0 := by unfold period; omega

def next (i : Fin n) : Fin n := ⟨if i.val+1 < n then i.val+1 else 0,by split <;> omega⟩

def index (s : Finset (Idx w)) : Fin s.card ↪o Idx w := s.orderEmbOfFin rfl

theorem mem (s : Finset (Idx w)) (i : Fin s.card) : index s i ∈ s :=
  s.orderEmbOfFin_mem rfl i

def color (s : Finset (Idx w)) (i : Fin s.card) := evenIdx (index s i)

/-- Distance in the padded word, measured in backbone edges. -/
def gap (s : Finset (Idx w)) (i : Fin s.card) : ℕ :=
  (index s (next i)).val + (if i.val+1 < s.card then 0 else period w) - (index s i).val

variable {s : Finset (Idx w)}

theorem forward (i : Fin s.card) (h : i.val+1 < s.card) :
    (index s i).val < (index s (next i)).val := by
  apply (index s).strictMono
  change i.val < (next i).val
  simp [next,h]

theorem seam (i : Fin s.card) (h : s.card ≤ i.val+1) : 3 ≤ gap s i := by
  rw [gap,ite_eq_right (not_lt.mpr h)]
  have := (index s i).isLt
  unfold period
  omega

theorem positive (i : Fin s.card) : 0 < gap s i := by
  by_cases h : i.val+1 < s.card
  · have := forward i h
    rw [gap,ite_eq_left h]
    omega
  have := seam i (le_of_not_gt h)
  omega

theorem gap_parity (i : Fin s.card) :
    gap s i % 2 = 0 ↔ color s i = color s (next i) := by
  have even := even_period w
  have p := positive i
  simp only [color,evenIdx,decide_eq_decide]
  by_cases h : i.val+1 < s.card <;> simp only [gap,h,↓reduceIte] at p ⊢ <;> omega

theorem gap_one (i : Fin s.card) :
    gap s i = 1 ↔ (index s i).val+1 = (index s (next i)).val := by
  by_cases h : i.val+1 < s.card
  · rw [gap,ite_eq_left h]
    omega
  have p := seam i (le_of_not_gt h)
  have q : (index s (next i)).val ≤ (index s i).val := by
    apply (index s).monotone
    change (next i).val ≤ i.val
    simp [next,h]
  omega

def marks (s : Finset (Idx w)) := Finset.univ.filter fun i => gap s i = 1

theorem not_all (h : 0 < s.card) : (marks s).card < s.card := by
  let i : Fin s.card := ⟨s.card-1,by omega⟩
  have a := seam i (by simp only [i]; omega)
  have sub : marks s ⊆ Finset.univ.erase i := by
    intro j hj
    have b := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun e => by subst j; omega,Finset.mem_univ _⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at b
  omega

def oriented (s : Finset (Idx w)) (i : Fin s.card) :=
  if evenIdx (index s i) then (index s i,index s (next i)) else (index s (next i),index s i)

theorem marks_le (h : s ⊆ hs w) : (marks s).card ≤ (bonds w).card := by
  apply Finset.card_le_card_of_injOn (oriented s)
  · intro i hi
    have a := (gap_one i).mp (Finset.mem_filter.mp hi).2
    have m := h (mem s i)
    have n := h (mem s (next i))
    change oriented s i ∈ bonds w
    unfold oriented
    split <;> simp only [bonds,Finset.mem_filter,cross,Finset.mem_product,mem_side,
      m,n,Along,true_and] <;> simp only [evenIdx,decide_eq_true_eq,decide_eq_false_iff_not] at * <;> omega
  · intro i hi j hj e
    have a := (gap_one i).mp (Finset.mem_filter.mp hi).2
    have b := (gap_one j).mp (Finset.mem_filter.mp hj).2
    apply (index s).injective
    unfold oriented at e
    split_ifs at e <;> simp only [Prod.mk.injEq,Fin.ext_iff] at e ⊢ <;> omega

end SquareFold.Circle
