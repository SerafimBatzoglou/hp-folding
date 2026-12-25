module
public import TriAPX.Bank

/-! A bank using eight private periodic labels retains a real contact
to its mate whenever the score loss is strictly below one forty-fourth
of the bank length. -/
@[expose] public section
namespace TriAPX.Bank
open Finset
variable {w : Word} {s : ℕ} (B : Bank w 8) {f : Fold w}

theorem exits (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < B.sites.card) :
    ∃ a ∈ f.scan, (∃ i ∈ roots a, i ∈ B.sites) ∧ ¬roots a ⊆ B.sites := by
  by_contra no
  have sub : B.sites ⊆ (markers w \ f.scan.biUnion roots) ∪ (B.inner f).biUnion roots := by
    intro i hi
    by_cases m : i ∈ f.scan.biUnion roots
    · obtain ⟨a,ha,ia⟩ := mem_biUnion.mp m
      have t : roots a ⊆ B.sites := by
        by_contra k
        exact no ⟨a,ha,⟨i,ia,hi⟩,k⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,t⟩,ia⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨B.marked hi,m⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := (f.extract cap odd).2.2.2
  have := B.covered cap tail f
  omega

/-- Exclusivity of the marker alphabet outside B and its mate M. -/
def Reserved (M : Finset (Idx w)) : Prop :=
  ∀ i ∈ B.sites, ∀ j ∈ markers w, (block w i).card = (block w j).card →
    j ∈ B.sites ∨ j ∈ M

theorem guard (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < B.sites.card)
    {M : Finset (Idx w)} (labels : B.Reserved M) :
    ∃ a ∈ f.scan, a ∈ f.contacts ∧
      ((root w a.1 ∈ B.sites ∧ root w a.2 ∈ M) ∨
       (root w a.2 ∈ B.sites ∧ root w a.1 ∈ M)) := by
  obtain ⟨a,ha,⟨i,hi,hb⟩,out⟩ := B.exits cap odd tail small
  obtain ⟨ct,_,sub,eq⟩ := f.scanned ha
  refine ⟨a,ha,ct,?_⟩
  simp only [roots,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact .inl ⟨hb,(labels _ hb _ (sub (by simp [roots])) eq).resolve_left
      (fun h => out (insert_subset hb (singleton_subset_iff.mpr h)))⟩
  exact .inr ⟨hb,(labels _ hb _ (sub (by simp [roots])) eq.symm).resolve_left
    (fun h => out (insert_subset h (singleton_subset_iff.mpr hb)))⟩

end TriAPX.Bank
