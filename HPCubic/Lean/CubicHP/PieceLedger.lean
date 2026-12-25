module

public import CubicHP.ScanTime
public import CubicHP.Ledger

/-! Build the ledger directly on the shortest-suffix partition.
The previous payment determines both the loan bit and the spare third.
The secondary count is computed independently of the optimization. -/
@[expose] public section
namespace CubicHP.Ratio.Mixed
noncomputable section

structure Decision where
  added : ℕ
  price : ℕ
  payment : ℕ

def Decision.code (d : Decision) := 2*d.added + if d.payment = 0 then 1 else 0
def credit (u : ℕ) := if u % 2 = 0 then 1 else 0

abbrev Policy := ℕ → ℕ → Decision

namespace Policy
open Suffix

variable {q : Policy} {p : ℕ → Prop} {i n N : ℕ}

def menu (q : Policy) : Menu := fun j u => (q j u).code
def count (q : Policy) (p : ℕ → Prop) := markers p (menu q)
def input (q : Policy) (p : ℕ → Prop) (j : ℕ) := state p (menu q) (prev p j)
def result (q : Policy) (p : ℕ → Prop) (j : ℕ) := q j (input q p j)

def entry (q : Policy) (p : ℕ → Prop) (j : ℕ) : Mixed.Piece :=
  ⟨targets p (prev p j) j,(result q p j).price,(result q p j).payment⟩

def book (q : Policy) (p : ℕ → Prop) :=
  run p (fun j ps => ps ++ [entry q p j]) []

def Valid (q : Policy) (p : ℕ → Prop) (N : ℕ) :=
  ∀ j, 0 < j → j ≤ N →
    1 ≤ (result q p j).added ∧ (result q p j).added ≤ sites p (prev p j) j ∧
    (result q p j).added ≤ 227 ∧ Local (credit (input q p j)) (entry q p j)

theorem markers_eq (v : Valid q p N) (h : Suffix.Piece p i n) (l : n ≤ N) :
    count q p n = count q p i + (result q p n).added := by
  have a := h.lt
  obtain ⟨x,y,z,_⟩ := v n (by omega) l
  rw [h.prev_eq] at y
  have e : menu q n (state p (menu q) i) / 2 = (result q p n).added := by
    unfold result input
    rw [h.prev_eq]
    unfold menu Decision.code
    split <;> omega
  unfold count
  rw [(h.update (menu q)).1,net_exact (by omega) (by omega) (by omega),e]

theorem carry (q : Policy) (h : Suffix.Piece p i n) :
    credit (state p (menu q) n) = (entry q p n).spare := by
  unfold credit
  rw [(h.update (menu q)).2]
  unfold entry result input
  rw [h.prev_eq]
  simp only [Piece.spare, menu, Decision.code]
  split_ifs <;> omega

theorem append (q : Policy) (h : Suffix.Piece p i n) :
    book q p n = book q p i ++ [entry q p n] := h.run_eq _ _

theorem total (q : Policy) (a : Balanced p N) (l : n ≤ N) :
    sum Piece.secondary (book q p n) = n - tally p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · simp [z,sum,book,run,visit]
    have h := a.piece (by omega) l
    have x := ih _ h.lt (h.lt.le.trans l)
    rw [append q h]
    simp only [sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at x ⊢
    rw [x]
    have := delta (p := p) h.lt.le
    have := tally.bound p (prev p n)
    unfold entry
    dsimp only
    omega

theorem chain (v : Valid q p N) (a : Balanced p N) (l : n ≤ N)
    (rest : List Mixed.Piece) (more : Accounted (credit (state p (menu q) n)) rest) :
    Accounted 1 (book q p n ++ rest) := by
  induction n using Nat.strong_induction_on generalizing rest with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      simpa [book,state,run,visit,credit] using more
    have h := a.piece (by omega) l
    have pay := (v n (by omega) l).2.2.2
    rw [append q h,List.append_assoc]
    rw [carry q h] at more
    exact ih _ h.lt (h.lt.le.trans l) (entry q p n :: rest) ⟨pay,more⟩

theorem accounted (v : Valid q p N) (a : Balanced p N) (l : n ≤ N) :
    Accounted 1 (book q p n) := by
  simpa only [List.append_nil] using chain v a l [] trivial

end Policy
end
end CubicHP.Ratio.Mixed
