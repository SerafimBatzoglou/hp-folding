module

public import SquareFold.ReplayPlain
public import SquareFold.ReplayMarked
public import SquareFold.TagPrice

/-! Every ordinary and terminal label pair has an offered input.
Discarding a negative sign forgets a mark. Neither the length nor
the order of the advances changes. -/
@[expose] public section
namespace SquareFold.Replay
open SquareFold.Units.Tag

def label (i : T) : Gaps :=
  match i.val with
  | 0 => [4]
  | 1 => [4,2]
  | 2 => [2,2]
  | 3 => [-4]
  | 4 => [-4,2]
  | 5 => [-2,2]
  | 6 => [4,-2]
  | 7 => [2,-2]
  | 8 => [-4,-2]
  | _ => [-2,-2]

def weak : Gaps → Gaps → Bool
  | [],[] => true
  | u::xs,v::ys => (u == v || u == (v.natAbs:ℤ)) && weak xs ys
  | _,_ => false

def unsigned (i : T) := (label i).map fun a => (a.natAbs:ℤ)

def requestSide (marked : Bool) (i j : T) :=
  if !marked || bonus i j == 0 then unsigned i
  else if 8 ≤ i ∧ 8 ≤ j then label i
  else if i = 8 then label 4
  else if i = 9 then label 7
  else if i = 6 ∧ reduced j = 4 then label 1
  else label i

def price (i j : T) : ℤ := 2 + ((label i).length * (label j).length : ℕ)

def ordinary (marked : Bool) (i j : T) : Feed :=
  base (requestSide marked i j) (requestSide marked j i) (if marked then bonus i j else 0)

def ending (i j : T) : Feed :=
  let x := (label i).headD 0
  let y := (label j).headD 0
  ⟨4,[x],[y],if x = -4 ∨ y = -4 ∨ (x = -2 ∧ y = -2) then 4 else 3⟩

def beginSide (i : T) : Gaps := 4 :: (unsigned i).tail

def beginning (i j : T) := base (beginSide i) (beginSide j) 0

def ordinaryTest (marked : Bool) (i j : T) :=
  let f := ordinary marked i j
  (inputs marked 0).contains f && weak f.a (label i) && weak f.b (label j) &&
    f.price == price i j + (if marked then bonus i j else 0)

set_option maxHeartbeats 2000000 in
theorem ordinary_checked : ∀ m : Bool, ∀ i j : T, ordinaryTest m i j = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem terminal_checked : ∀ i j : T, (inputs true 0).contains (ending i j) = true ∧
    terminal i j ≤ (ending i j).price := by decide +kernel

theorem begin_checked : ∀ i j : T, (plainInputs 3).contains (beginning i j) = true ∧
    (beginning i j).price = price i j := by decide +kernel

theorem start_allowed (marked : Bool) (i j : T) {m : ℕ} (h : m ≠ 0) (g : m ≠ 4) :
    beginning i j ∈ inputs marked m := by
  have e : plainInputs m = plainInputs 3 := by simp [plainInputs,h]
  have a := (begin_checked i j).1
  simp only [inputs,g,↓reduceIte,e,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (List.contains_iff_mem.mp a)))

theorem closed (m : Bool) : Closed m := by
  cases m
  · exact Plain.closed
  exact Marked.closed

end SquareFold.Replay
