module

public import HP3D.Holes

/-! A geometric loss identity with separate accounts for edges
between deleted stations, between moved H's, and from a moved H
to a retained station. Each undirected edge used in an account
has to be counted only once. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

abbrev Bond := Site × Site

def bonds (S T : Finset Site) : Finset Bond :=
  (S ×ˢ T).filter fun e => Adj e.1 e.2

variable {S T B D K E : Finset Site} {A C : Finset Bond}

theorem bonds_card (S T : Finset Site) : (bonds S T).card = links S T := by
  rw [links_sum,bonds,card_filter,sum_product]

@[simp] theorem bond_mem {x y : Site} : (x,y) ∈ bonds S T ↔ x ∈ S ∧ y ∈ T ∧ Adj x y := by
  simp [bonds,and_assoc]

structure Directed (A : Finset Bond) (S : Finset Site) : Prop where
  edges : A ⊆ bonds S S
  once : ∀ e ∈ A, e.swap ∉ A

theorem Directed.volume_le (p : Directed A S) : 2*A.card ≤ volume S := by
  have f : A.image Prod.swap ⊆ bonds S S := by
    intro _ h
    obtain ⟨⟨x,y⟩,u,rfl⟩ := mem_image.mp h
    obtain ⟨l,r,t⟩ := bond_mem.mp (p.edges u)
    exact bond_mem.mpr ⟨r,l,adj_symm t⟩
  have d : Disjoint A (A.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨v,k,rfl⟩ := mem_image.mp j
    exact p.once _ k i
  have := card_le_card (union_subset p.edges f)
  rw [card_union_of_disjoint d,card_image_of_injective _ Prod.swap_injective,bonds_card] at this
  rw [two_mul]
  exact this

theorem loss_identity (s : D ⊆ S) (k : S \ D ⊆ B)
    (deg : ∀ x ∈ S, (FccHP.star x ∩ S).card ≤ 9) :
    volume S + volume D + volume (B \ S) + 2*links (B \ S) (S \ D) ≤
      volume B + 18*D.card := by
  let R := S \ D
  let M := B \ S
  have a : Disjoint D R := disjoint_left.mpr fun _ h u => (mem_sdiff.mp u).2 h
  have b : D ∪ R = S := union_sdiff_of_subset s
  have x := volume_union a
  rw [b] at x
  have y := links_union a D
  rw [b,links_comm S D,links_comm R D] at y
  change links D S = volume D + links D R at y
  have t : links D S ≤ 9*D.card := by
    calc
      _ ≤ ∑ _p ∈ D, 9 := sum_le_sum fun _ h => deg _ (s h)
      _ = _ := by simp [mul_comm]
  have j : Disjoint M R := disjoint_left.mpr fun _ h u =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp u).1
  have v := volume_mono (union_subset (show M ⊆ B from sdiff_subset) k)
  rw [volume_union j] at v
  change volume S + volume D + volume M + 2*links M R ≤ _
  omega

/-- A deleted site can release one unit on an edge to another
deleted station. The no-reversal test prevents a second claim. -/
theorem directed_image {ι : Type} {I : Finset ι} {f g : ι → Site}
    (e : ∀ i ∈ I, f i ∈ D ∧ g i ∈ D ∧ Adj (f i) (g i))
    (sep : ∀ i ∈ I, ∀ j ∈ I, f i = g j → g i ≠ f j) :
    Directed (I.image fun i => (f i,g i)) D := by
  constructor
  · intro z u
    obtain ⟨i,h,rfl⟩ := mem_image.mp u
    exact bond_mem.mpr (e i h)
  intro z u w
  obtain ⟨i,l,rfl⟩ := mem_image.mp u
  obtain ⟨j,r,b⟩ := mem_image.mp w
  exact sep j r i l (congrArg Prod.fst b) (congrArg Prod.snd b)

end HP3D.Lower
