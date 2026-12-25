module

public import SquareFold.CloseOrigin

/-! A slot is itself a circular bin for the two-group bound. This
also deals with labels which are distinct but occupy the same slot. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C : Finset ℤ} {n i j L : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

theorem Placed.bunch (a : Placed b U V A v i) (p : Indexed b U V u n v) (hi : i < n) :
    Bunch b U V A u := by
  have sep (y : ℤ) (m : y ∈ V) : y ≤ v i ∨ v (i+1) ≤ y := by
    by_contra! bad
    have l := count_lt (p.mem _ hi) bad.1
    have r := count_lt m bad.2
    rw [p.rank _ hi.le] at l
    rw [p.rank _ (by omega)] at r
    omega
  refine ⟨a.sub,a.clear,?_⟩
  by_cases k : i+1 < n
  · have h := p.tokens _ (p.mem _ k)
    refine ⟨_,h.1,h.2,?_⟩
    intro x m y j
    have := sep y j
    have := p.tokens _ j
    have := p.sites x (a.sub m)
    have := a.slot x m
    unfold roll
    split_ifs <;> omega
  refine ⟨u,le_rfl,by have := b.pos; omega,?_⟩
  intro x m y j
  have l := sep y j
  rw [show i+1=n by omega,p.last] at l
  have := p.tokens _ j
  have := p.sites x (a.sub m)
  have := a.slot x m
  unfold roll
  split_ifs <;> omega

def TripleCase (n a L : ℕ) :=
  (n = 16 ∧ 31 ≤ a ∧ L = 17) ∨ (n = 15 ∧ 32 ≤ a ∧ L = 20)

theorem Indexed.two_relaxed (p : Indexed b U V u n v) (z : Low b 12)
    (size : TripleCase n U.card L) (a : Placed b U V A v i) (d : Placed b U V B v j)
    (hi : i < n) (hj : j < n) : (A ∪ B).card ≤ L := by
  have h : PairCase V.card U.card (L - (if n = 16 then 2 else 3)) := by
    rw [p.size]
    unfold TripleCase at size
    unfold PairCase
    split <;> omega
  exact (p.toFrame.two_bunches z h (a.bunch p hi) (d.bunch p hj)).trans (Nat.sub_le _ _)

theorem Indexed.triple15 (p : Indexed b U V u 15 v) (z : Low b 12) (big : 32 ≤ U.card)
    (a : Placed b U V A v 0) (d : Placed b U V B v i) (c : Placed b U V C v j)
    (lo : 0 < i) (mid : i < j) (hi : j < 15)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (l : B.card ≤ A.card) (r : C.card ≤ A.card) :
    A.card + B.card + C.card ≤ 20 := by
  have f := p.three_slots z a d c lo mid hi ha hb hc
  exact f.fifteen lo mid hi (p.peak15 z big a) l r
    (p.pair15 z big a d lo (mid.trans hi) l)
    (p.pair15 z big a c (lo.trans mid) hi r)

end SquareFold.Swing.Arcs
