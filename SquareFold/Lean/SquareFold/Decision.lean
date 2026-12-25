module

public import SquareFold.PartialPath

/-! Binary splits expose just the gaps needed to certify a schedule.
A branch may be dropped only if all n distinct gaps are unit. -/
@[expose] public section
namespace SquareFold.Circle.Partial

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ} {s : Info n}

def Info.yes (s : Info n) (i : Fin n) : Info n := ⟨i::s.unit,s.long⟩
def Info.no (s : Info n) (i : Fin n) : Info n := ⟨s.unit,i::s.long⟩
def empty : Info n := ⟨[],[]⟩

theorem count (t : s.fits g) (d : s.unit.Nodup) : s.unit.length ≤ units g := by
  rw [← List.toFinset_card_of_nodup d]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.1 i (List.mem_toFinset.mp hi)⟩

/-- r is a separately checked lower bound on the perimeter term.
Keeping it explicit avoids reducing a square root in every leaf. -/
def request (m j r u : ℕ) :=
  if m ≤ 6 ∧ j < 2 then
    (3 * min (2*m+1+j) (min (m*(m+j)-u) (2*(2*m+j)-r-u)) + 7)/8
  else rungTarget m

theorem request_le {r u : ℕ} (low : r ≤ rim (2*m+j)) (h : u ≤ units g) :
    need m j (units g) ≤ request m j r u := by
  simp only [request,need,adjusted]
  split <;> omega

inductive Tree (n : ℕ) where
  | leaf (p : Path n)
  | branch (i : Fin n) (yes no : Tree n)
  | impossible
deriving Repr

namespace Tree

def test (target : ℕ → ℕ) (c : Fin n → Bool) : Info n → Tree n → Bool
  | s,leaf p => decide s.unit.Nodup && p.test s c &&
      decide (target s.unit.length ≤ p.value s)
  | s,branch i y z => test target c (s.yes i) y && test target c (s.no i) z
  | s,impossible => decide (s.unit.Nodup ∧ n ≤ s.unit.length)

theorem verified {r : ℕ} (v : valid m j c g) (low : r ≤ rim (2*m+j))
    (t : s.fits g) {a : Tree n} (h : test (request m j r) c s a = true) :
    ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g := by
  induction a generalizing s with
  | impossible =>
    rw [test,decide_eq_true_eq] at h
    exact False.elim ((not_le.mpr v.2.2.2.2) (h.2.trans (count t h.1)))
  | leaf p =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ok,le⟩ := Path.validated v t h.1.2
    exact ⟨_,ok,(request_le low (count t h.1.1)).trans (h.2.trans le)⟩
  | branch i y z left right =>
    rw [test,Bool.and_eq_true] at h
    by_cases unit : g i = 1
    · apply left _ h.1
      refine ⟨?_,t.2⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|b
      · exact unit
      exact t.1 _ b
    apply right _ h.2
    refine ⟨t.1,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|b
    · exact unit
    exact t.2 _ b

theorem enough {r : ℕ} (v : valid m j c g) (low : r ≤ rim (2*m+j)) (a : Tree n)
    (h : test (request m j r) c empty a = true) :
    ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g :=
  verified v low (by simp [Info.fits,empty]) h

end Tree
end SquareFold.Circle.Partial
