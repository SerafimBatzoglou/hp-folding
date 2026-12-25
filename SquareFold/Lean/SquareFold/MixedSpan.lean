module

public import SquareFold.MixedRead

/-! The first and last represented references of a group enclose
no centers. Count their rank interval even if it contains additional
unrepresented references. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Swing
open Sites (Board)
variable {w : Word} {b : Board w} {S U V G H : Finset ℤ} {x v : ℕ → ℤ}
    {f : ℕ → Bool} {u P W : ℤ} {a n i j k z : ℕ}

def Vacant (U G : Finset ℤ) :=
  ∀ y ∈ G, ∀ z ∈ G, ∀ x ∈ U, x < y ∨ z < x

structure RankSpan (x v : ℕ → ℤ) (n : ℕ) (G : Finset ℤ) (i j : ℕ) : Prop where
  order : i ≤ j
  last : j < n
  first_mem : v i ∈ G
  last_mem : v j ∈ G
  clear : Rows.Clear x v i j
  count : G.card ≤ j+1-i

theorem Listing.span (p : Listing P U x) (q : Listing P V v) (a : Fits P u U)
    (c : Fits P u V) (sub : G ⊆ V) (ne : G.Nonempty)
    (vac : Vacant (U.image (lift P u)) (G.image (lift P u))) :
    ∃ i j, RankSpan x (q.view u) V.card (G.image (lift P u)) i j := by
  let D := G.image (lift P u)
  have dn : D.Nonempty := ne.image _
  have ranks : ∀ y ∈ D, ∃ i, i < V.card ∧ q.view u i = y := by
    intro y hy
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp hy
    exact q.locate c (sub m)
  have bounds : ∀ y ∈ D, u+P ≤ y ∧ y < u+2*P := by
    intro y hy
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp hy
    exact c.range (sub m)
  have small := D.min'_mem dn
  have big := D.max'_mem dn
  obtain ⟨i,_,l⟩ := ranks _ small
  obtain ⟨j,hj,r⟩ := ranks _ big
  have left : q.view u i ∈ D := l.symm ▸ small
  have right : q.view u j ∈ D := r.symm ▸ big
  have cover (y : ℤ) (m : y ∈ D) : q.view u i ≤ y ∧ y ≤ q.view u j := by
    rw [l,r]
    exact ⟨Finset.min'_le _ _ m,Finset.le_max' _ _ m⟩
  have mono := q.view_mono u
  refine ⟨i,j,mono.le_iff_le.mp (cover _ left).2,hj,left,right,?_,?_⟩
  · intro t
    by_cases e : x t < q.view u i
    · exact .inl e
    by_cases g : q.view u j < x t
    · exact .inr g
    exact vac _ left _ right _ (p.recover a t ((bounds _ left).1.trans (le_of_not_gt e))
      ((le_of_not_gt g).trans_lt (bounds _ right).2))
  have fit : D ⊆ (Finset.Icc i j).image (q.view u) := by
    intro y m
    obtain ⟨t,_,rfl⟩ := ranks y m
    have h := cover _ m
    exact Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr
      ⟨mono.le_iff_le.mp h.1,mono.le_iff_le.mp h.2⟩,rfl⟩
  have total := (Finset.card_le_card fit).trans Finset.card_image_le
  rwa [Nat.card_Icc] at total

def Block (x v : ℕ → ℤ) (n : ℕ) (G : Finset ℤ) :=
  G.Nonempty → ∃ i j, RankSpan x v n G i j

namespace Rows
variable (p : Rows b S a n x v f)
include p

theorem one_group (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (stop : Stop n a k z) (g : Block x v n G) : G.card ≤ z := by
  by_cases ne : G.Nonempty
  · obtain ⟨i,j,h⟩ := g ne
    have := p.single low len cost stop h.clear
    have := h.count
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
  omega

theorem two_groups (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (grid : GapGrid n a k z) (g : Block x v n G) (h : Block x v n H)
    (ord : Before G H) : G.card+H.card ≤ z := by
  by_cases e : G.Nonempty
  · by_cases d : H.Nonempty
    · obtain ⟨i,j,t⟩ := g e
      obtain ⟨l,r,q⟩ := h d
      have sep := p.partners.increasing.lt_iff_lt.mp (ord _ t.last_mem _ q.first_mem)
      have := p.double low len cost grid t.clear q.clear t.order sep q.order
        (by have := q.last; omega)
      exact (Nat.add_le_add t.count q.count).trans this
    rw [Finset.not_nonempty_iff_eq_empty.mp d,Finset.card_empty,Nat.add_zero]
    exact p.one_group low len cost grid.1 g
  rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty,Nat.zero_add]
  exact p.one_group low len cost grid.1 h

end Rows
end SquareFold.Mixed
