module

public import SquareHP.SparseLoss

/-! A literal list of triples with at least g indices. A padding
    entry always refers to the same three resources. -/
@[expose] public section
namespace SquareHP.Rails.TripleList

abbrev Triple (g : ℕ) := Fin g × Fin g × Fin g

variable {g : ℕ} (L : List (Triple g)) (pos : 0 < g)

def pad (p : 0 < g) : Triple g := (⟨0,p⟩,⟨0,p⟩,⟨0,p⟩)

def entry (p : 0 < g) (i : ℕ) := L[i]?.getD (pad p)

def input (p : 0 < g) : Instance where
  s := ⟨max g L.length,g,p,le_max_left _ _⟩
  X i := (entry L p i).1.val
  Y i := (entry L p i).2.1.val
  Z i := (entry L p i).2.2.val
  valid i _ := ⟨(entry L p i).1.isLt,(entry L p i).2.1.isLt,(entry L p i).2.2.isLt⟩

def realPart (M : Finset ℕ) := M.filter (fun i => i < L.length)

def unpack (p : 0 < g) (M : Finset ℕ) := (realPart L M).image (entry L p)

include pos

theorem get {i : ℕ} (h : i < L.length) : entry L pos i = L[i] := by
  simp [entry,h]

theorem beyond {i : ℕ} (h : L.length ≤ i) : entry L pos i = pad pos := by
  simp [entry,List.getElem?_eq_none h]

theorem member {M : Finset ℕ} {t : Triple g} (h : t ∈ unpack L pos M) : t ∈ L := by
  obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp h
  rw [get L pos (Finset.mem_filter.mp u).2]
  exact List.getElem_mem _

theorem row_exists {t : Triple g} (h : t ∈ L) :
    ∃ i, i < L.length ∧ entry L pos i = t := by
  obtain ⟨i,a,b⟩ := List.getElem_of_mem h
  exact ⟨i,a,(get L pos a).trans b⟩

theorem agree {M : Finset ℕ} (m : (input L pos).Feasible M) {i j : ℕ}
    (a : i ∈ M) (b : j ∈ M)
    (same : (entry L pos i).1 = (entry L pos j).1 ∨
            (entry L pos i).2.1 = (entry L pos j).2.1 ∨
            (entry L pos i).2.2 = (entry L pos j).2.2) : i = j := by
  by_contra bad
  obtain ⟨x,y,z⟩ := m.2 _ a _ b bad
  rcases same with e|e|e
  · exact x (congrArg Fin.val e)
  · exact y (congrArg Fin.val e)
  exact z (congrArg Fin.val e)

theorem one_pad {M : Finset ℕ} (m : (input L pos).Feasible M) :
    M.card ≤ (unpack L pos M).card+1 := by
  have inj : Set.InjOn (entry L pos) ↑(realPart L M) := by
    intro i hi j hj e
    exact agree L pos m (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      (.inl (congrArg Prod.fst e))
  rw [unpack,Finset.card_image_of_injOn inj]
  have b : (M \ realPart L M).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,y⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨z,w⟩ := Finset.mem_sdiff.mp hj
    have u : L.length ≤ i := le_of_not_gt fun e => y (Finset.mem_filter.mpr ⟨x,e⟩)
    have v : L.length ≤ j := le_of_not_gt fun e => w (Finset.mem_filter.mpr ⟨z,e⟩)
    exact agree L pos m x z (.inl (by rw [beyond L pos u,beyond L pos v]))
  have s : realPart L M ⊆ M := Finset.filter_subset _ _
  have := Finset.card_sdiff_add_card_eq_card s
  omega

end SquareHP.Rails.TripleList
