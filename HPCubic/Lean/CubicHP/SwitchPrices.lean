module

public import CubicHP.SegmentReading

/-! Replace the actual mixed price by a sum over switches of the
two full prefixes. This includes arbitrarily large pieces. No marker
choices, added sites or loans occur on the right-hand side. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
noncomputable section
open Suffix LocalPlan Finset
open scoped Classical

/-- A switch after j is worth three thirds for one target, six for at
least two, with two extra for a long target when both tests pass. -/
def bill (p : ℕ → Prop) (L j : ℕ) :=
  if p j ∧ j+1 < L ∧ ¬p (j+1) then
    if j+2 < L ∧ ¬p (j+2) then
      if j+3 < L ∧ ¬p (j+3) ∧ 0 < j ∧ p (j-1) ∧ ¬singleton p j then 8 else 6
    else 3
  else 0

def invoices (p : ℕ → Prop) (L : ℕ) := ∑ j ∈ range L, bill p L j

variable {p : ℕ → Prop} {i n L k : ℕ}

theorem slot_rank (a : i ≤ n) (l : k < sites p i n) :
    i ≤ slot p i n 0 k ∧ slot p i n 0 k < n ∧ p (slot p i n 0 k) ∧
      tally p (slot p i n 0 k) = tally p i + k := by
  have := delta (p := p) a
  have h : tally p i + k < tally p n := by omega
  obtain ⟨x,y,z⟩ := tally.locate_spec h
  exact ⟨le_of_not_gt fun e => (Nat.not_lt_of_le (Nat.le_add_right _ _))
    ((tally.locate_lt h).mp e),x,y,z⟩

theorem gap_end (a : i ≤ n) (l : k < sites p i n) :
    slot p i n 0 (k+1) ≤ n ∧
    tally p (slot p i n 0 (k+1)) = tally p i + (k+1) := by
  rcases Nat.eq_or_lt_of_le (show k+1 ≤ sites p i n from l) with eq|lt
  · have := delta (p := p) a
    have e : slot p i n 0 (k+1) = n := tally.locate_end (by omega)
    rw [e]
    omega
  obtain ⟨_,r,_,e⟩ := slot_rank a lt
  exact ⟨r.le,e⟩

theorem gap_target (a : i ≤ n) (l : k < sites p i n) (t : ℕ)
    (x : 0 < t) (y : t ≤ amount p i n k) :
    slot p i n 0 k+t < n ∧ ¬p (slot p i n 0 k+t) := by
  obtain ⟨u,v,w,r⟩ := slot_rank a l
  obtain ⟨b,c⟩ := gap_end a l
  have d : slot p i n 0 k < slot p i n 0 (k+1) := by
    by_contra! e
    have := tally.mono p e
    omega
  have before : slot p i n 0 k+t < slot p i n 0 (k+1) := by
    have := delta (p := p) u
    have := delta (p := p) (u.trans d.le)
    unfold amount LocalPlan.total at y
    omega
  refine ⟨before.trans_le b,fun m => ?_⟩
  have := tally.before (Nat.lt_add_of_pos_right x) w
  have := tally.before before m
  omega

theorem per_switch (a : i ≤ n) (l : k < sites p i n) (b : n ≤ L) :
    priceAt p i n k ≤ bill p L (slot p i n 0 k) := by
  have e := (slot_rank a l).2.2.1
  have step (t : ℕ) (x : 0 < t) (y : t ≤ amount p i n k) :
      slot p i n 0 k+t < L ∧ ¬p (slot p i n 0 k+t) := by
    obtain ⟨u,v⟩ := gap_target a l t x y
    exact ⟨u.trans_le b,v⟩
  unfold priceAt
  by_cases extra : bonus p i n k
  · rw [ite_eq_left extra]
    obtain ⟨q,f,g,h⟩ := extra
    have e₁ := step 1 (by decide) (by omega)
    have e₂ := step 2 (by decide) (by omega)
    have e₃ := step 3 (by decide) q
    rw [bill,ite_eq_left ⟨e,e₁⟩,ite_eq_left e₂,ite_eq_left ⟨e₃.1,e₃.2,by omega,g,h⟩]
    omega
  rw [ite_eq_right extra]
  by_cases y : 1 ≤ amount p i n k
  · rw [bill,ite_eq_left ⟨e,step 1 (by decide) y⟩]
    by_cases t : 2 ≤ amount p i n k
    · rw [ite_eq_left (step 2 (by decide) t)]
      split <;> omega
    split_ifs <;> omega
  omega

theorem add_piece (a : i ≤ n) (b : n ≤ L) :
    (∑ j ∈ range i, bill p L j) + due p i n (sites p i n) ≤ ∑ j ∈ range n, bill p L j := by
  let f := slot p i n 0
  let s := range (sites p i n)
  have atSlot (k : ℕ) (l : k ∈ s) :
      i ≤ f k ∧ f k < n ∧ p (f k) ∧ tally p (f k) = tally p i + k :=
    slot_rank a (mem_range.mp l)
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy e
    have k := (atSlot x hx).2.2.2
    rw [e] at k
    have := (atSlot y hy).2.2.2
    omega
  have gap : Disjoint (range i) (s.image f) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨k,l,rfl⟩ := mem_image.mp h
    exact (mem_range.mp hx).not_ge (atSlot k l).1
  have sub : range i ∪ s.image f ⊆ range n := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_range.mpr ((mem_range.mp h).trans_le a)
    obtain ⟨k,l,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (atSlot k l).2.1
  apply le_trans _ (sum_le_sum_of_subset (f := bill p L) sub)
  rw [sum_union gap,sum_image inj]
  exact Nat.add_le_add_left (sum_le_sum fun _ l => per_switch a (mem_range.mp l) b) _

open Mixed

theorem side {q : Policy} {N : ℕ} (a : Balanced p N) (b : L ≤ N)
    (rate : ∀ t u, (q t u).price = price p t) :
    sum Mixed.Piece.price (Policy.book q p L) ≤ invoices p L := by
  suffices aux : ∀ n ≤ L, sum Mixed.Piece.price (Policy.book q p n) ≤
      ∑ j ∈ range n, bill p L j from aux _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l
    by_cases e : n = 0
    · simp [e,Mixed.sum,Policy.book,run,visit]
    have z := a.piece (by omega) (l.trans b)
    have init := ih _ z.lt (z.lt.le.trans l)
    rw [Policy.append q z]
    simp only [Mixed.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,Policy.entry,Policy.result,rate]
    exact le_trans (Nat.add_le_add_right init _) (add_piece z.lt.le l)

open Circle

def switches (w : Word) :=
  let a := LocalPlan.plans w
  invoices (primary w) (a.cut w) + invoices (opposite w) (a.other w)

theorem actual_price (w : Word) :
    (LocalPlan.plans w).price w ≤ switches w := by
  let a := LocalPlan.plans w
  have := a.split w
  apply Nat.add_le_add
  · apply side (q := a.forward) (Suffix.left w) (by omega : a.cut w ≤ size w)
    intro t u
    simp only [a,LocalPlan.plans,LocalPlan.decisions,Double.Choices.plans,Double.choose]
    split <;> rfl
  · apply side (q := a.backward) (Suffix.right w) (by omega : a.other w ≤ size w)
    intro t u
    simp only [a,LocalPlan.plans,LocalPlan.decisions,Double.Choices.plans,Double.choose]
    split <;> rfl

end
end CubicHP.Ratio.Frontier
