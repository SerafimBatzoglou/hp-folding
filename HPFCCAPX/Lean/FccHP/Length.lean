module

public import FccHP.Average

/-! The length comparison of STRIPS for all folds. The first set pays
for defects, word exceptions and sparse bends. The second pays for
failures of the strip clock after averaging along axial segments. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {N k M R T J : ℕ} {S : Finset (Idx w)}

/-- The exceptional set may use any superset of the word seeds. -/
theorem strip_length_at (f : Fold w) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (space : Room N M J) (seeds : pieceSeeds w k M ⊆ S) :
    ∃ F : Finset (Idx w), F.card * (2*J+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ f.discarded S R T ∪ F → f.Clocked N k M J i := by
  classical
  let E := f.discarded S R T
  let F := Finset.univ.filter fun i => Center i ∧ i ∉ E ∧ ¬ f.Clocked N k M J i
  have bad (i) (h : i ∈ F) := (Finset.mem_filter.mp h).2.2.2
  refine ⟨F,?_,?_⟩
  · have size : (f.black ×ˢ dirs).card = (hs w).card * 12 := by
      rw [Finset.card_product,twelve,black,Finset.card_image_of_injective _ f.unique]
    rw [← size]
    apply mass_bound F _ (f.Sends N k M J)
    · intro i hi
      obtain ⟨m,n,_⟩ := (Finset.mem_filter.mp hi).2
      exact sends_many space (center_bounded m lo le room length wide seeds n)
    · intro r _
      exact receives_few space bad r
  · intro i m out
    by_contra n
    have good : i ∉ E := fun h => out (Finset.mem_union_left _ h)
    exact out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,good,n⟩))

theorem strip_length (f : Fold w) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (space : Room N M J) (seeds : pieceSeeds w k M ⊆ S) :
    ∃ E F : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + S.card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*J+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ E ∪ F → f.Clocked N k M J i := by
  obtain ⟨F,sz,h⟩ := f.strip_length_at lo le room length wide space seeds
  exact ⟨f.discarded S R T,F,f.discard_bound _ _ _,sz,h⟩

/-- A concrete choice of all scales under the hypotheses of STRIPS.
The term tipCost M is quadratic, including truncation at both ends. -/
theorem length_theorem (f : Fold w) (R T k M : ℕ) (lower : 10000 ≤ 2*k) (upper : 2*k ≤ M)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) :
    ∃ E F : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * (2*(M*(M+4)+4+2*M)+2) ∧
      ∀ i : Idx w, Center i → i ∉ E ∪ F → f.Clocked (R/4) k M (R/1000) i := by
  change 100000000*M ≤ R at large
  exact f.strip_length (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,by omega⟩ (Finset.Subset.refl _)

end FccHP.Fold
