module

public import HP3D.Recovered

/-! Two units per single-partner repair. The second is either a
realized new edge or an edge between two deleted sites. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

variable {ι : Type} {I : Finset ι} {S B D : Finset Site} {v w j q : ι → Site}

/-- v is the old site, w the new one, j the next station
and q a station whose retention is unknown. -/
structure Restored (I : Finset ι) (v w j q : ι → Site) (S B D : Finset Site) : Prop where
  old : ∀ i ∈ I, v i ∈ D
  moved : ∀ i ∈ I, w i ∈ B \ S
  kept : ∀ i ∈ I, j i ∈ S \ D
  near : ∀ i ∈ I, q i ∈ S
  one : ∀ i ∈ I, Adj (w i) (j i)
  two : ∀ i ∈ I, Adj (w i) (q i)
  rebate : ∀ i ∈ I, Adj (v i) (q i)
  unique : Set.InjOn v I
  injective : Set.InjOn w I
  distinct : ∀ i ∈ I, j i ≠ q i
  separate : ∀ i ∈ I, ∀ k ∈ I, v i = q k → q i ≠ v k

namespace Restored
variable (p : Restored I v w j q S B D)
include p

theorem direct :
    I.card + (I.filter fun i => q i ∉ D).card ≤ links (B \ S) (S \ D) := by
  let A := I.image fun i => (w i,j i)
  let C := (I.filter fun i => q i ∉ D).image fun i => (w i,q i)
  have a : A ⊆ bonds (B \ S) (S \ D) := by
    intro e h
    obtain ⟨i,l,rfl⟩ := mem_image.mp h
    exact bond_mem.mpr ⟨p.moved i l,p.kept i l,p.one i l⟩
  have c : C ⊆ bonds (B \ S) (S \ D) := by
    intro e h
    obtain ⟨i,l,rfl⟩ := mem_image.mp h
    obtain ⟨l,d⟩ := mem_filter.mp l
    exact bond_mem.mpr ⟨p.moved i l,mem_sdiff.mpr ⟨p.near i l,d⟩,p.two i l⟩
  have d : Disjoint A C := by
    apply disjoint_left.mpr
    intro e h k
    obtain ⟨i,l,rfl⟩ := mem_image.mp h
    obtain ⟨i',l',r⟩ := mem_image.mp k
    have eq := p.injective (mem_filter.mp l').1 l (congrArg Prod.fst r)
    subst i'
    exact p.distinct i l (congrArg Prod.snd r.symm)
  have h := card_le_card (union_subset a c)
  rw [card_union_of_disjoint d,bonds_card] at h
  unfold A C at h
  rwa [card_image_of_injOn (fun _ l _ r e => p.injective l r (congrArg Prod.fst e)),
    card_image_of_injOn (fun _ l _ r e =>
      p.injective (mem_filter.mp l).1 (mem_filter.mp r).1 (congrArg Prod.fst e))] at h

theorem indirect :
    Directed ((I.filter fun i => q i ∈ D).image fun i => (v i,q i)) D := by
  apply directed_image
  · intro i h
    obtain ⟨l,g⟩ := mem_filter.mp h
    exact ⟨p.old i l,g,p.rebate i l⟩
  exact fun i h k t => p.separate _ (mem_filter.mp h).1 _ (mem_filter.mp t).1

theorem payment :
    4*I.card ≤ volume D + 2*links (B \ S) (S \ D) := by
  have u := p.indirect.volume_le
  have h := p.direct
  rw [card_image_of_injOn (fun _ l _ r e =>
    p.unique (mem_filter.mp l).1 (mem_filter.mp r).1 (congrArg Prod.fst e))] at u
  have := card_filter_add_card_filter_not (s:=I) (fun i => q i ∈ D)
  omega

theorem loss (sub : D ⊆ S) (ret : S \ D ⊆ B)
    (deg : ∀ x ∈ S, (FccHP.star x ∩ S).card ≤ 9) :
    volume S + 4*I.card ≤ volume B + 18*D.card := by
  have := loss_identity sub ret deg
  have := p.payment
  omega

end Restored
end HP3D.Lower
