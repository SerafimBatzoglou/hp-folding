module

public import SquareFold.SiteIntervals

/-! Reindex the bill by the time at which each block is drawn.
The only incoming opening block is the one transferred from the
X-to-Y division. The destination can have no base pairs at all. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing SquareFold.Units
open Cuts (boundary destination)

def transfers (A B : Finset ℤ) (k : ℤ) :=
  (A ×ˢ B).filter fun p => boundary A B p ∧ destination A B p = k

def keep (A B : Finset ℤ) (block : ℤ × ℤ → ℤ) (p : ℤ × ℤ) :=
  if boundary A B p then 0 else block p

variable {A B s t : Finset ℤ} {k : ℤ} {block : ℤ × ℤ → ℤ}
  {w : Word} {b : Board w} {m : Bool} {p q : ℤ × ℤ}

theorem billing :
    Cuts.bill (heads s) (reflect (-1) (heads t)) (price m s t) block k =
      total m s t k (∑ p ∈ transfers (heads s) (reflect (-1) (heads t)) k, block p)
        (keep (heads s) (reflect (-1) (heads t)) block) := by
  unfold Cuts.bill total transfers fiber
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold account keep destination
  by_cases h : boundary (heads s) (reflect (-1) (heads t)) p
  · simp only [h,↓reduceIte,true_and,zero_add,add_comm]
  simp only [h,↓reduceIte,false_and,zero_add]
  split <;> simp

theorem transferred (e : p ∈ transfers A B k) :
    p.1 ∈ A ∧ p.2 ∈ B ∧ boundary A B p ∧ destination A B p = k := by
  obtain ⟨h,z⟩ := Finset.mem_filter.mp e
  exact ⟨(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2,z⟩

theorem single (d : Disjoint A B) (e : p ∈ transfers A B k) :
    ∑ q ∈ transfers A B k, block q = block p := by
  apply Finset.sum_eq_single_of_mem p e
  intro q h ne
  obtain ⟨a,c,i,u⟩ := transferred e
  obtain ⟨l,r,j,v⟩ := transferred h
  exact (ne (Cuts.transfer_inj d l r a c j i (v.trans u.symm))).elim

structure Dispatch {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ)
    (block : ℤ × ℤ → ℤ) : Prop where
  moved : ∀ p, p.1 ∈ heads s → p.2 ∈ reflect (-1) (heads t) →
    boundary (heads s) (reflect (-1) (heads t)) p →
    Initial b m s t (destination (heads s) (reflect (-1) (heads t)) p) (block p)
  kept : ∀ k p, Belongs s t k p → ¬ boundary (heads s) (reflect (-1) (heads t)) p →
    Following b m s t k p (block p)

theorem Dispatch.place (d : Dispatch b m s t block) (f : Frame s t b.n b.hit)
    (high : 5 < Cuts.bill (heads s) (reflect (-1) (heads t)) (price m s t) block k) :
    Nonempty (Placement b.sites m
      (Cuts.bill (heads s) (reflect (-1) (heads t)) (price m s t) block k)) := by
  rw [billing] at high ⊢
  apply Bridges.place _ f high
  apply intervals f
  · by_cases e : (transfers (heads s) (reflect (-1) (heads t)) k).Nonempty
    · obtain ⟨p,h⟩ := e
      obtain ⟨a,c,i,u⟩ := transferred h
      rw [single f.apart h,← u]
      exact d.moved p a c i
    left
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty]
  intro p h
  unfold keep
  split
  · exact Or.inl rfl
  exact d.kept k p h ‹_›

end SquareFold.Sites
