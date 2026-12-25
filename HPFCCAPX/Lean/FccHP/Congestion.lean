module

public import FccHP.Extrema

/-! Counting disjoint prefixes that either stay in a finite window
or visit a designated exit site. -/
@[expose] public section
namespace FccHP
variable {α : Type} {S : Finset α} {P : α → ℕ → Site} {k : ℕ}

def DisjointWalks (S : Finset α) (P : α → ℕ → Site) (k : ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i < k, ∀ j < k, P a i = P b j → a = b ∧ i = j

def Uses (p : ℕ → Site) (k : ℕ) (A G : Finset Site) :=
  (∀ i < k, p i ∈ A) ∨ ∃ i < k, p i ∈ G

theorem Uses.mono {p : ℕ → Site} {A G B H : Finset Site}
    (l : Uses p k A G) (a : A ⊆ B) (g : G ⊆ H) : Uses p k B H := by
  rcases l with e|⟨i,m,t⟩
  · exact .inl (fun i h => a (e i h))
  · exact .inr ⟨i,m,g t⟩

theorem congestion {A G : Finset Site} (h : DisjointWalks S P k)
    (use : ∀ a ∈ S, Uses (P a) k A G) : S.card*k ≤ A.card + G.card*k := by
  classical
  let C := S.filter fun a => ∀ i < k, P a i ∈ A
  let D := S \ C
  have sub : C ⊆ S := Finset.filter_subset _ _
  have low : C.card*k ≤ A.card := by
    have l : (C ×ˢ Finset.range k).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun t => P t.1 t.2)
      · rintro ⟨a,i⟩ z
        obtain ⟨m,n⟩ := Finset.mem_product.mp z
        exact (Finset.mem_filter.mp m).2 i (Finset.mem_range.mp n)
      · rintro ⟨a,i⟩ z ⟨b,j⟩ t e
        obtain ⟨m,n⟩ := Finset.mem_product.mp z
        obtain ⟨u,v⟩ := Finset.mem_product.mp t
        have w := h _ (sub m) _ (sub u) _ (Finset.mem_range.mp n) _ (Finset.mem_range.mp v) e
        exact Prod.ext w.1 w.2
    simpa only [Finset.card_product,Finset.card_range] using l
  have gate (a : α) (m : a ∈ D) : ∃ i < k, P a i ∈ G := by
    obtain ⟨z,l⟩ := Finset.mem_sdiff.mp m
    exact (use a z).resolve_left (fun t => l (Finset.mem_filter.mpr ⟨z,t⟩))
  let pick (a : α) := if z : a ∈ D then Classical.choose (gate a z) else 0
  have hit (a : α) (m : a ∈ D) : pick a < k ∧ P a (pick a) ∈ G := by
    simp only [pick,dite_eq_left m]
    exact Classical.choose_spec (gate a m)
  have high : D.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (fun a => P a (pick a))
    · intro a m
      exact (hit a m).2
    · intro a m b n e
      exact (h a (Finset.mem_sdiff.mp m).1 b (Finset.mem_sdiff.mp n).1
        _ (hit a m).1 _ (hit b n).1 e).1
  have total : S.card = C.card+D.card := by
    rw [Nat.add_comm]
    exact (Finset.card_sdiff_add_card_eq_card sub).symm
  rw [total,Nat.add_mul]
  exact Nat.add_le_add low (Nat.mul_le_mul_right _ high)

end FccHP
