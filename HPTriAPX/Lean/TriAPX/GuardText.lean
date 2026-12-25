module
public import TriAPX.HubRacks

/-! Read an eight-periodic guard from the triple identifiers and the
actual binary spelling. Ranks are computed by finite search. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α : Type} {k : ℕ} (B : Triples α)

def firstH (a : α) := B.spelling.pad+B.pos a
def lastH (a : α) := B.firstH a+4*B.tag a+6

theorem full_span (a : α) : B.firstH a ≤ B.lastH a := by unfold lastH; omega

theorem last_bound (a : α) : B.lastH a ≤ B.spelling.pad+B.s := by
  have := B.stop a
  unfold lastH firstH
  omega

variable [Fintype α]

theorem covers {I : Segment} (f : Fin k → α)
    (h : ∀ i, I.lo ≤ B.firstH (f i) ∧ B.lastH (f i) ≤ I.hi) :
    I.covers (univ.image fun i => B.mark (f i)) := by
  intro j m z p
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have t := B.spelling.extent (a := (f i,1)) p
  change B.spelling.pad + B.startAt (f i,1) ≤ z.val ∧
    z.val ≤ B.spelling.pad + B.startAt (f i,1)+4*B.label (f i,1) at t
  simp [startAt,label] at t
  have g := h i
  unfold lastH firstH at g
  unfold Segment.contains
  omega

structure Run (B : Triples α) (k : ℕ) where
  key : Fin k → α
  base : ℕ
  increase : ∀ i j, i < j → B.firstH (key i) < B.firstH (key j)
  tags : ∀ i, B.tag (key i) = base + i.val%8 + 1

namespace Run
variable {B} (U : B.Run k)

def atRank (i : Fin k) := B.mark (U.key i)

theorem strict (i j : Fin k) : (U.atRank i).val < (U.atRank j).val ↔ i < j := by
  have g (a b : Fin k) (lt : a < b) : (U.atRank a).val < (U.atRank b).val := by
    have e := U.increase a b lt
    unfold firstH at e
    rw [atRank,atRank,B.mark_val,B.mark_val]
    omega
  refine ⟨fun h => ?_,g i j⟩
  rcases lt_trichotomy i j with a|a|a
  · exact a
  · subst j; exact (lt_irrefl _ h).elim
  exact (g j i a).asymm h |>.elim

theorem unique : Function.Injective U.atRank := by
  intro i j eq
  have g := U.strict i j
  have t := U.strict j i
  rw [eq] at g t
  omega

def rank (z : Idx B.word) := ∑ i, if U.atRank i = z then i.val else 0

theorem rank_eq (i : Fin k) : U.rank (U.atRank i) = i.val := by
  simp [rank,U.unique.eq_iff]

theorem count : (univ.image U.atRank).card = k := by
  rw [card_image_of_injective _ U.unique,card_univ,Fintype.card_fin]

def bank : Bank B.word 8 where
  sites := univ.image U.atRank
  marked := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact B.marker _
  rank := U.rank
  bounded z m := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    rw [U.rank_eq,U.count]
    exact i.isLt
  sorted x hx y hy := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [U.rank_eq,U.rank_eq]
    exact U.strict _ _
  period x hx y hy lt eq := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [U.rank_eq,U.rank_eq]
    have := (U.strict i j).mp lt
    rw [atRank,atRank,B.mark_size,B.mark_size,U.tags,U.tags] at eq
    exact ⟨j.val/8-i.val/8,by omega⟩

end Run
end TriAPX.Triples
