module

public import CubicHP.RowLedger

/-! Produce individual edited slots in reading order. A dummy's rank
is the marker immediately before its insertion. Slots also retain
the action number, so an anchor can retrieve its route. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Finset

structure Slot where
  rank : ℕ
  owner : ℕ
  dummy : Bool
  bonus : ℕ
  deriving Repr, DecidableEq

def Slot.cost (s : Slot) := s.dummy.toNat

namespace Action

def survivors (a : Action) :=
  (List.range a.width).filter fun j => !(a.rule.deleted.contains j)

def credit (a : Action) (j : ℕ) :=
  (if j = a.rule.anchor then a.rule.bonus else 0) +
  (if j = a.width-1 then a.rule.direct.toNat else 0)

def slots (a : Action) (k i : ℕ) : List Slot :=
  (a.survivors.map fun j => ⟨k+j,i,false,a.credit j⟩) ++
  if a.rule.padLong && a.long then [⟨k+(a.width-1),i,true,0⟩] else []

variable {a : Action}

theorem mem_survivors (j : ℕ) : j ∈ a.survivors ↔ j < a.width ∧ j ∉ a.rule.deleted := by
  simp [survivors]

theorem distinct (a : Action) : a.survivors.Nodup := List.nodup_range.filter _

theorem OK.length (e : a.OK) :
    a.survivors.length = a.width-a.rule.killed := by
  have sub : a.rule.deleted.toFinset ⊆ range a.width := by
    intro j b
    exact mem_range.mpr (e.fits.2.2.1 j (List.mem_toFinset.mp b)).2
  have split : (range a.width) \ a.rule.deleted.toFinset = a.survivors.toFinset := by
    ext j
    simp [mem_survivors]
  have g := card_sdiff_add_card_eq_card sub
  rw [split,List.toFinset_card_of_nodup a.distinct,List.toFinset_card_of_nodup e.fits.2.1,
    card_range] at g
  unfold Recipe.killed
  omega

theorem OK.credit_sum (e : a.OK) :
    (a.survivors.map a.credit).sum = a.rule.gross := by
  obtain ⟨_,_,_,p,q,_,d,_⟩ := e.fits
  have h : a.rule.anchor ∈ a.survivors.toFinset :=
    List.mem_toFinset.mpr ((mem_survivors _).mpr ⟨p,q⟩)
  rw [← List.sum_toFinset _ a.distinct]
  change (∑ i ∈ a.survivors.toFinset, a.credit i) = _
  unfold credit
  simp only [sum_add_distrib,sum_ite_eq',h,ite_true,Recipe.gross]
  by_cases u : a.rule.direct
  · have b : a.width-1 ∈ a.survivors.toFinset := by
      rw [List.mem_toFinset,mem_survivors]
      refine ⟨by omega,fun r => ?_⟩
      have := (d u).2 _ r
      omega
    simp [b]
  · simp [Bool.eq_false_iff.mpr u]

theorem OK.credit_max (e : a.OK) (j : ℕ) : a.credit j ≤ 9 := by
  obtain ⟨_,_,_,_,_,p,d,_⟩ := e.fits
  unfold credit
  by_cases u : a.rule.direct
  · have := (d u).1
    simp only [u,Bool.toNat_true]
    split <;> split <;> omega
  · simp only [Bool.eq_false_iff.mpr u,Bool.toNat_false,ite_self,Nat.add_zero]
    split <;> omega

theorem OK.slots (e : a.OK) (k i : ℕ) :
    (a.slots k i).length = a.kept ∧
    ((a.slots k i).map Slot.cost).sum = a.added ∧
    ((a.slots k i).map Slot.bonus).sum = a.rule.gross ∧
    ∀ z ∈ a.slots k i, z.bonus ≤ 9 := by
  have last : ∀ z ∈ a.slots k i, z.bonus ≤ 9 := by
    intro z b
    rcases List.mem_append.mp b with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact e.credit_max _
    · split at h <;> simp at h
      rw [h]; exact Nat.zero_le _
  refine ⟨?_,?_,?_,last⟩
  · unfold Action.slots
    rw [List.length_append,List.length_map,e.length]
    simp only [kept,added,Recipe.added]
    cases b : (a.rule.padLong && a.long) <;> simp
  · unfold Action.slots
    simp only [List.map_append,List.map_map,List.sum_append,Function.comp_def,Slot.cost,
      Bool.toNat_false,added,Recipe.added]
    cases b : (a.rule.padLong && a.long) <;> simp [Slot.cost]
  · unfold Action.slots
    simp only [List.map_append,List.map_map,List.sum_append,Function.comp_def,e.credit_sum]
    split <;> simp

end Action

def generate : List Action → ℕ → ℕ → List Slot
  | [],k,i => [⟨k,i,false,0⟩]
  | a::xs,k,i => a.slots k i ++ generate xs (k+a.width) (i+1)

theorem accounting {xs : List Action} (v : ∀ a ∈ xs, a.OK) (k i : ℕ) :
    (generate xs k i).length = markers xs ∧
    ((generate xs k i).map Slot.cost).sum = extras xs ∧
    ((generate xs k i).map Slot.bonus).sum = bonuses xs ∧
    ∀ z ∈ generate xs k i, z.bonus ≤ 9 := by
  induction xs generalizing k i with
  | nil => simp [generate,markers,extras,bonuses,Slot.cost]
  | cons a xs ih =>
    obtain ⟨l,d,b,m⟩ := (v a List.mem_cons_self).slots k i
    obtain ⟨r,e,g,h⟩ := ih (fun x t => v x (List.mem_cons_of_mem _ t)) (k+a.width) (i+1)
    rw [generate]
    refine ⟨?_,?_,?_,fun z t => (List.mem_append.mp t).elim (m z) (h z)⟩
    · rw [List.length_append,l,r]; simp [markers,Nat.add_assoc]
    · rw [List.map_append,List.sum_append,d,e]; simp [extras]
    · rw [List.map_append,List.sum_append,b,g]; simp [bonuses]

end CubicHP.Ratio.Frontier.Interval.Edit
