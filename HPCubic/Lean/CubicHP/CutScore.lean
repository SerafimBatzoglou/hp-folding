module

public import CubicHP.CutLedger

/-! Turn a payment for retained centers and intact tiles into the
232-contact inequality. Only four positions per track are at risk. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Slide
open Finset Bands

def width (a : ℕ) := (a-3)/2

theorem trim (a : ℕ) : 2*a ≤ 4*width a+8 ∧ 3*a ≤ 6*width a+12 := by
  unfold width
  omega

namespace Roll

def slots (s : Roll) (j : ℕ) := s.side j false ∪ s.side j true

/-- Keep ordinary positions too, with their zero credits. A surviving
set of size at least 4n−16 allows one leading and three trailing
exceptions on each of the four tracks. -/
def Paid (s : Roll) (j c : ℕ) : Prop :=
  let n := width (s.length j)
  5 ≤ s.length j → ∃ kept ⊆ s.slots j, 4*n ≤ kept.card+16 ∧
    6*n + mass kept s.bonus ≤ c+4+3*s.tally j s.dummy

variable {s : Roll} {j c k : ℕ} {x y : Offer}

theorem disjoint (s : Roll) (j : ℕ) : Disjoint (s.side j false) (s.side j true) := by
  rw [Finset.disjoint_left]
  intro i l r
  have a := (mem_filter.mp l).2.1
  have b := (mem_filter.mp r).2.1
  exact Bool.false_ne_true (a.symm.trans b)

theorem Correct.loss (u : s.Correct k x y) (l : j < s.size) {kept : Finset ℕ}
    (h : kept ⊆ s.slots j) (n : 4*width (s.length j) ≤ kept.card+16) :
    s.tally j s.bonus ≤ mass kept s.bonus + 216 := by
  have t : (s.slots j).card = 2*s.length j := by
    rw [slots,card_union_of_disjoint (s.disjoint j),u.equal l,length,two_mul]
  have size : (s.slots j \ kept).card ≤ 24 := by
    have := card_sdiff_add_card_eq_card h
    have := (trim (s.length j)).1
    omega
  have small : ∑ i ∈ s.slots j \ kept, s.bonus i ≤ ∑ _i ∈ s.slots j \ kept, (9:ℕ) := by
    apply sum_le_sum
    intro i hi
    apply u.max
    rcases mem_union.mp (mem_sdiff.mp hi).1 with b|b <;>
      exact mem_range.mp (mem_filter.mp b).1
  simp only [sum_const,smul_eq_mul] at small
  have split : ∑ i ∈ s.slots j \ kept, s.bonus i + mass kept s.bonus = s.tally j s.bonus := by
    rw [mass,sum_sdiff h,slots,sum_union (s.disjoint j)]
    rfl
  omega

theorem Correct.bound (u : s.Correct k x y) (l : j < s.size) (p : s.Paid j c) :
    3*s.length j + s.tally j s.bonus ≤ c+232+3*s.tally j s.dummy := by
  by_cases h : 5 ≤ s.length j
  · obtain ⟨kept,a,b,d⟩ := p h
    have := u.loss l a b
    have := (trim (s.length j)).2
    omega
  have := u.bonus_le l
  omega

theorem Correct.score (u : s.Correct k x y) (p : ∀ j < s.size, s.Paid j c) :
    3*(k:ℚ)/2 + gainPair k x y ≤ c+232 := by
  obtain ⟨j,l,_,g⟩ := u.counts.some_cut
  apply g.trans
  rw [show credit (s.p+s.q) s.q j s.color (point s.dummy s.bonus) = _ from u.value l]
  have a : 3*(s.length j:ℚ) + s.tally j s.bonus ≤ c+232+3*(s.tally j s.dummy:ℚ) := by
    exact_mod_cast u.bound l (p j l)
  linarith only [a]

end Roll

structure Comparison (k c P : ℕ) (a : Tilings) : Prop where
  graph : Graph P (rows a)
  pair : ∀ t u, ∃ s : Roll, s.Correct k (rows a false t) (rows a true u) ∧
    ∀ j < s.size, s.Paid j c

theorem Comparison.circular {k c P : ℕ} {a : Tilings} (r : Comparison k c P a) :
    Circular k c P a := by
  refine ⟨?_,?_,r.graph⟩
  · intro i t
    obtain ⟨_,h,_⟩ := r.pair t t
    cases i
    · rw [h.front.markers]; exact_mod_cast h.left
    rw [h.rear.markers]; exact_mod_cast h.right
  intro t u
  obtain ⟨_,h,v⟩ := r.pair t u
  exact h.score v

def Program : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w →
    ∃ a, Comparison (minority w) (c w).score ((LocalPlan.plans w).price w) a

theorem Program.walk (r : Program) : CircularWalk := by
  obtain ⟨c,h,g⟩ := r
  refine ⟨c,h,fun w l => ?_⟩
  obtain ⟨a,u⟩ := g w l
  exact ⟨a,u.circular⟩

end Slide

theorem cuts_suffice (p : Slide.Program) : Target := circular_suffices p.walk

end CubicHP.Ratio
