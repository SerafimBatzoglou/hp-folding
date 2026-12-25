module

public import HP3D.Row

/-! A stack exposes its two left endpoints, even when it has just
one level. The step across a cut may move one unit left. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP

theorem extCell {p q : Cell} (a : p 0 = q 0) (b : p 1 = q 1) (c : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  · exact a
  · exact b
  exact c

theorem coords (p : Cell) : pt (p 0) (p 1) (p 2) = p := extCell rfl rfl rfl

def exposed (u p : Cell) := p 2 = u 2 → p 1 = u 1 → u 0 ≤ p 0

def slab (x y : Cell) : Set Cell :=
  {p | x 2 ≤ p 2 ∧ p 2 ≤ y 2 ∧ exposed x p ∧ exposed y p}

structure Stack (a : Gaps) (x y : Cell) (B : Finset Site) : Prop where
  order : x 2 ≤ y 2
  separate : x 2 = y 2 → x 1 ≠ y 1
  placed : Placed a (slab x y) x y (5*a.length) B

variable {x y z t : Cell} {a b : Gaps} {B C : Finset Site}

def Joinable (y z : Cell) :=
  z 2 = y 2+1 ∧ z 1 = y 1 ∧ (z 0 = y 0 ∨ z 0 = y 0-1)

def joint (y z : Cell) := left (y 0) (y 1) (y 2) ∪ left (z 0) (z 1) (z 2)

theorem Joinable.wire (h : Joinable y z) (n : ℕ) :
    Placed [n] (joint y z) y z 5 {site y,site z} := by
  obtain ⟨d,c,e⟩ := h
  have u := (seam_left (y 0) (z 0) (y 1) (y 2) e).1 n
  rw [← d,← c,coords z] at u
  rw [c,coords y] at u
  unfold joint
  rw [c]
  exact u

theorem Stack.append (p : Stack a x y B) (q : Stack b z t C) (h : Joinable y z) (n : ℕ) :
    Stack (a ++ [n] ++ b) x t (B ∪ C) := by
  have u := p.order
  have v := q.order
  have w := h.1
  have i := p.separate
  have j := q.separate
  have r : ∀ d ∈ slab x y, d ∈ joint y z → d = y := by
    intro d hd e
    have m := hd.2.1
    rcases e with e|e
    · obtain ⟨a,b,c⟩ := e
      exact extCell (le_antisymm a (hd.2.2.2 c b)) b c
    have := e.2.2
    omega
  have l : ∀ d ∈ slab x y ∪ joint y z, d ∈ slab z t → d = z := by
    rintro d (e|e|e) hd
    · have := e.2.1; have := hd.1; omega
    · have := e.2.2; have := hd.1; omega
    obtain ⟨a,b,c⟩ := e
    exact extCell (le_antisymm a (hd.2.2.1 c b)) b c
  refine ⟨by omega,by omega,?_⟩
  apply ((p.placed.append (h.wire n) r).append q.placed l).mono
  · intro d e
    simp only [slab,joint,left,Set.mem_union,Set.mem_ofPred_eq,exposed] at e ⊢
    rcases e with ((⟨_,_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩)|⟨_,_,_,_⟩) <;> refine ⟨by omega,by omega,?_,?_⟩ <;>
      intro h₁ h₂ <;> first | solve_by_elim | omega
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  exact Finset.union_subset_union (Finset.subset_union_left) (Finset.Subset.refl _)

theorem Stack.earns (p : Stack a x y B) (r : ℕ) :
    credit (a ++ [r]) B ≤ 10*gain 4 (a ++ [r]) + 176280 := by
  apply p.placed.earns 4 r (fun _ h => ⟨h.1,h.2.1⟩)
  simp [budget]
  omega

end HP3D.Lower
