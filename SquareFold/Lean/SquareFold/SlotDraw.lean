module

public import SquareFold.SlotIntervals

/-! Four comparisons for one interval. The left and right lower
bounds refer to the numbers of available Y midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

def AllowedAt (k L H s t : ℕ) : Prop :=
  0 < s → (k+1 ≤ L ∨ k+1 ≤ H → s+t ≤ k) ∧
    min L t + min H s ≤ k ∧ min L s + min H t ≤ k

theorem Setup.offerAt (h : Setup b T U V R) (k i j : ℕ) :
    ∃ f : Fold w, paid f b.sites < 2*k+1 →
      AllowedAt k i (V.card+1-j) (band U V i j).card R.card := by
  classical
  by_cases ne : (band U V i j).Nonempty
  case neg => exact ⟨line w,fun _ p => (ne (Finset.card_pos.mp p)).elim⟩
  obtain ⟨L,H,q,l,r⟩ := h.ordered ne
  obtain ⟨f₁,a⟩ := q.single
  obtain ⟨f₂,c⟩ := q.rotate.rotate.single
  obtain ⟨f₃,d⟩ := q.mixed
  obtain ⟨f₄,e⟩ := q.rotate.mixed
  simp only [shift_card] at c e
  let F : Finset (Fold w) := {f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₁,by simp [F]⟩
  refine ⟨f,fun low _ => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : (paid z b.sites:ℤ) < 2*k+1 :=
    by have := mx z m; omega
  have one := a.trans_lt (top _ (by simp [F]))
  have two := c.trans_lt (top _ (by simp [F]))
  have three := d.trans_lt (top _ (by simp [F]))
  have four := e.trans_lt (top _ (by simp [F]))
  refine ⟨?_,?_,?_⟩
  · omega
  · have g := Nat.add_le_add (min_le_min l (le_refl R.card))
      (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl (band U V i j).card))
    omega
  have g := Nat.add_le_add (min_le_min l (le_refl (band U V i j).card))
    (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl R.card))
  omega

theorem bands_at (U V : Finset ℤ) (k i j : ℕ) (ij : i ≤ j) (hi : j ≤ k) :
    U.card = (band U V 0 i).card + (band U V i j).card +
      (band U V j k).card + (band U V k (V.card+1)).card := by
  have add (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
      (band U V a b).card + (band U V b c).card = (band U V a c).card := by
    have dis : Disjoint (band U V a b) (band U V b c) := by
      rw [Finset.disjoint_left]
      intro x m n
      exact (Finset.mem_filter.mp m).2.2.not_ge (Finset.mem_filter.mp n).2.1
    rw [← Finset.card_union_of_disjoint dis]
    congr 1
    ext x
    simp only [band,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro (⟨m,h,k⟩|⟨m,h,k⟩) <;> exact ⟨m,by omega⟩
    rintro ⟨m,h,k⟩
    by_cases l : rank V x < b
    · exact Or.inl ⟨m,h,l⟩
    exact Or.inr ⟨m,by omega⟩
  rw [add 0 i j (by omega) ij,add 0 j k (by omega) hi]
  have eq : band U V 0 k ∪ band U V k (V.card+1) = U := by
    ext x
    have h : rank V x ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [band,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun p => p.elim And.left And.left,fun m => by
      by_cases l : rank V x < k
      · exact Or.inl ⟨m,by omega⟩
      exact Or.inr ⟨m,by omega⟩⟩
  have dis : Disjoint (band U V 0 k) (band U V k (V.card+1)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_filter.mp a).2.2.not_ge (Finset.mem_filter.mp b).2.1
  rw [← Finset.card_union_of_disjoint dis,eq]

abbrev Allowed := AllowedAt 20

theorem Setup.offer (h : Setup b T U V R) (i j : ℕ) :
    ∃ f : Fold w, paid f b.sites < 41 →
      Allowed i (V.card+1-j) (band U V i j).card R.card :=
  h.offerAt 20 i j

theorem bands (U V : Finset ℤ) (i j : ℕ) (ij : i ≤ j) (hi : j ≤ 21) :
    U.card = (band U V 0 i).card + (band U V i j).card +
      (band U V j 21).card + (band U V 21 (V.card+1)).card :=
  bands_at U V 21 i j ij hi

end SquareFold.Swing.Window
