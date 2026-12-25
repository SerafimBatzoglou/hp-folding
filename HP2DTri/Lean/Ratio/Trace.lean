module
public import Ratio.MobileGoal
public import Ratio.Catalog

/-! A sequence of edge indices records an explicit path. Its flags,
endpoint and total credit are recovered from the certified graph. -/
@[expose] public section
namespace Ratio.Pack

namespace Trace

def flagAt (x : ℕ) := kind (Offer.tag (book.data x))
def next (x : ℕ) := Offer.dst (book.data x)
def flags (xs : List ℕ) := xs.map flagAt
def score : List ℕ → ℕ
  | [] => 0
  | x::xs => Offer.credit (book.data x) + score xs
def finish (i : ℕ) : List ℕ → ℕ
  | [] => i
  | x::xs => finish (next x) xs
def path (i : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => decide (x < book.count) && Nat.beq (Offer.src (book.data x)) i &&
      path (next x) xs

theorem sound {i : ℕ} {xs : List ℕ} (h : path i xs) :
    mobile.Path i (flags xs) (finish i xs) (score xs) := by
  induction xs generalizing i with
  | nil => exact .nil i
  | cons x xs ih =>
    rw [path,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
    exact .cons ⟨x,h.1.1,h.1.2,rfl,rfl,rfl⟩ (ih h.2)

def valid (xs : List ℕ) :=
  path 0 xs && Nat.beq (field (stateData (finish 0 xs)) 3 1) 1

theorem accepts {xs : List ℕ} (h : valid xs) : mobile.Accept 0 (flags xs) (score xs) := by
  obtain ⟨p,t⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨_,sound p,Nat.beq_eq.mp t⟩

def word (rev : Bool) (xs : List ℕ) := if rev then (flags xs).reverse else flags xs

def test (rev : Bool) (xs : List ℕ) :=
  valid xs && decide (2 * upper (word rev xs) ≤ 3 * score xs)

theorem paid {rev : Bool} {xs : List ℕ} (h : test rev xs) : ShortPlan (word rev xs) := by
  obtain ⟨e,p⟩ := Bool.and_eq_true_iff.mp h
  cases rev with
  | false => exact one_case (accepts e) (of_decide_eq_true p)
  | true =>
    apply reverse_case _ (of_decide_eq_true p)
    simp only [word,ite_true,List.reverse_reverse]
    exact accepts e

def read (bits : ℕ) (n : ℕ) := (List.range n).map fun i => field bits (8+18*i) 18
def edges (bits : ℕ) := read bits (field bits 2 6)
def reversed (bits : ℕ) := Nat.beq (field bits 1 1) 1
def lookup (bits : ℕ) := Catalog.records[field bits 2 10]?

def direct (bits : ℕ) :=
  if field bits 0 1 = 0 then word (reversed bits) (edges bits)
  else match lookup bits with
    | none => []
    | some b => b.flags (reversed bits)

def check (bits : ℕ) :=
  if field bits 0 1 = 0 then test (reversed bits) (edges bits)
  else (lookup bits).isSome

theorem verified {bits : ℕ} (h : check bits) : ShortPlan (direct bits) := by
  unfold check at h
  unfold direct
  split at h
  · next e => rw [ite_eq_left e]; exact paid h
  · next e =>
    rw [ite_eq_right e]
    obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp h
    rw [eq]
    exact Layout.short (List.all_eq_true.mp Catalog.records_ok b (List.mem_of_getElem? eq)) _

end Trace
end Ratio.Pack
