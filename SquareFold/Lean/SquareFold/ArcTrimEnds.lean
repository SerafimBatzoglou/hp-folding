module

public import SquareFold.SwingCut

/-! Take an interval of centers, keeping a separation of four from
each retained boundary midpoint. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)

def span (U : Finset ℤ) (a c : ℤ) := U.filter fun x => a ≤ x ∧ x < c

def core (U : Finset ℤ) (a c : ℤ) := U.filter fun x => a+4 ≤ x ∧ x+4 ≤ c

variable {U V R : Finset ℤ} {n a c u v : ℤ}

theorem trim (t : Tight n U) (a c : ℤ) :
    (span U a c).card ≤ (core U a c).card+2 := by
  let L := span U a (a+4)
  let H := span U (c-4) c
  have one (j : ℤ) : (span U j (j+4)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x i y k
    obtain ⟨m,g,h⟩ := Finset.mem_filter.mp i
    obtain ⟨p,l,r⟩ := Finset.mem_filter.mp k
    rcases lt_trichotomy x y with e|e|e
    · have := (t _ m _ p e).1.1
      omega
    · exact e
    have := (t _ p _ m e).1.1
    omega
  have sub : span U a c ⊆ core U a c ∪ L ∪ H := by
    intro x hx
    simp only [span,Finset.mem_filter] at hx
    simp only [L,H,span,core,Finset.mem_union,Finset.mem_filter,hx.1,true_and]
    omega
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hi : H.card ≤ 1 := by simpa only [H,sub_add_cancel] using one (c-4)
  have lo : L.card ≤ 1 := one a
  have := Finset.card_union_le (core U a c) L
  omega

theorem span_count (U : Finset ℤ) (ac : a ≤ c) :
    (front U a).card + (span U a c).card = (front U c).card := by
  have d : Disjoint (front U a) (span U a c) := by
    rw [Finset.disjoint_left]
    exact fun _ i j => (Finset.mem_filter.mp j).2.1.not_gt (Finset.mem_filter.mp i).2
  rw [← Finset.card_union_of_disjoint d]
  congr 1
  ext x
  simp only [front,span,Finset.mem_union,Finset.mem_filter]
  by_cases m : x ∈ U <;> simp only [m,false_and,true_and,or_self]
  omega

/-- An interval and its two outside arcs. The points from U need
only be mutually spaced. Before trimming, they can coincide with V. -/
def Clear (n : ℤ) (U V : Finset ℤ) :=
  ∀ x ∈ U, ∀ y ∈ V, (x-y)%2 = 0 ∧
    (x+4 ≤ y ∨ y+4 ≤ x) ∧ x+4 ≤ y+n ∧ y+4 ≤ x+n

theorem Clear.tight (t : Tight n U) (d : Tight n V) (h : Clear n U V) :
    Tight n (U ∪ V) := by
  intro x i y j e
  rcases Finset.mem_union.mp i with i|i <;> rcases Finset.mem_union.mp j with j|j
  · exact t _ i _ j e
  · have := h x i y j
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  · have := h y j x i
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  exact d _ i _ j e

theorem core_clear (all : ∀ y ∈ V, u ≤ y ∧ y < u+n)
    (parity : ∀ x ∈ U, ∀ y ∈ V, (x-y)%2 = 0)
    (lo : u ≤ a) (hi : c ≤ u+n)
    (sep : ∀ y ∈ R, y ≤ a ∨ c ≤ y) (sub : R ⊆ V) : Clear n (core U a c) R := by
  intro x i y j
  obtain ⟨p,q,r⟩ := Finset.mem_filter.mp i
  have := all y (sub j)
  have := sep y j
  exact ⟨parity _ p _ (sub j),by omega,by omega,by omega⟩

end SquareFold.Swing.Arcs
