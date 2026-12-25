module

public import CubicHP.FrontierCheck

/-! Compact literals for the certificate rows. The packing, sorting
and splitting of batches impose no trusted conditions on the proof. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

def leaf {α : Type} (v : α) : ℕ → α := fun _ => v
def split {α : Type} (pivot : ℕ) (l r : ℕ → α) : ℕ → α :=
  fun i => if i < pivot then l i else r i

def bagAux : ℕ → ℕ → Bag
  | 0, _ => []
  | n+1, x => (byte x 0,byte x 1)::bagAux n (x >>> 16)

def bag (x : ℕ) := bagAux (x &&& 63) (x >>> 6)

def card (f d a b c e : ℕ) : Card := ⟨f,d,bag a,bag b,bag c,bag e⟩

def index : Stream → ℕ
  | [x] => x
  | [x,y] => 19*(x+1)+y
  | _ => 0

abbrev Look := ℕ → Plan

def tape (key : Key) (g : Bag) (pick : Look) : Tape :=
  ⟨key,g,fun w => pick (index w),fun w => (pick (index (after w))).table⟩

def recheck (g : Program) (deck : ℕ → Card) (n hi : ℕ) : ℕ → List ℕ → Bool
  | i,[] => hi == i
  | i,t::ts => check g deck n i t && recheck g deck n hi (i+1) ts

def Part (g : Program) (deck : ℕ → Card) (n i j : ℕ) :=
  ∀ k, i ≤ k → k < j → Certified g deck n k

variable {g : Program} {deck : ℕ → Card} {n i j k : ℕ}

theorem checked (ts : List ℕ) (h : recheck g deck n j i ts) :
    Part g deck n i j := by
  induction ts generalizing i with
  | nil =>
    simp only [recheck,beq_iff_eq] at h
    exact fun _ _ _ => by omega
  | cons t ts ih =>
    simp only [recheck,Bool.and_eq_true] at h
    intro a l u
    rcases l.eq_or_lt with rfl|r
    · exact ⟨t,h.1⟩
    exact ih h.2 _ r u

theorem Part.append (a : Part g deck n i j) (b : Part g deck n j k) : Part g deck n i k := by
  intro x l u
  rcases lt_or_ge x j with r|r
  · exact a x l r
  exact b x r u

theorem finish (good : g.compile) (pos : 2 ≤ n) (a : (deck 0).start 2)
    (b : (deck 1).start 3) (all : Part g deck n 0 n) (d : ℕ) (zs : List Pair) :
    g.config.Bound d zs :=
  (closed good pos a b (fun i => all i (Nat.zero_le _))).bound d zs

end CubicHP.Ratio.Frontier.Packed
