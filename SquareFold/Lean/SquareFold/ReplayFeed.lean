module

public import SquareFold.ReplayMoves

/-! The two insertion alphabets. Modes 0,1,2,3,4 are ordinary,
lone reversed opening, other reversed ending, root, terminal.
The root record is an initial placeholder, never a move interface. -/
@[expose] public section
namespace SquareFold.Replay

structure Feed where
  mode : ℕ
  a : Gaps
  b : Gaps
  price : ℤ
deriving Repr, DecidableEq

structure Node where
  mode : ℕ
  rows : List Record
deriving Repr, DecidableEq

def start : Record := ⟨[],[],3,0⟩
def root : Node := ⟨3,[start]⟩

def crossed (m : ℕ) := m == 1 || m == 2

def cross {α : Type} (xs : List α) (f : α → α → List Feed) : List Feed :=
  xs.flatMap fun x => xs.flatMap fun y => f x y

def base (x y : Gaps) (extra : ℤ) : Feed :=
  ⟨0,x,y,2 + ((x.length * y.length:ℕ):ℤ) + extra⟩

def plainInputs (m : ℕ) : List Feed :=
  cross ([[4],[4,2]] ++ if m = 0 then [[2,2]] else []) fun x y => [base x y 0]

def specialInputs : List Feed :=
  cross ([[-4],[-4,2],[-2,2],[4,-2],[2,-2]] : List Gaps) (fun x y =>
    if (x = [4,-2] ∧ (y = [-2,2] ∨ y = [-4,2])) ∨
       (y = [4,-2] ∧ (x = [-2,2] ∨ x = [-4,2])) then []
    else [base x y (if x.headD 0 = -4 ∨ y.headD 0 = -4 then 2 else 1)]) ++
  ([[4,2],[2,2]] : List Gaps).flatMap (fun x => [base x [-4,2] 1,base [-4,2] x 1]) ++
  cross [[-4,-2],[-2,-2]] (fun x y => [base x y 2])

def blockInputs (marked : Bool) (m : ℕ) : List Feed :=
  if crossed m then cross [2,4] (fun x y => [⟨2,[x],[y],2⟩])
  else [⟨if m = 3 then 1 else 2,[4],[4],if marked then 3 else 4⟩]

def finals : List Feed :=
  cross [2,4,-2,-4] fun x y =>
    [⟨4,[x],[y],if x = -4 ∨ y = -4 ∨ (x = -2 ∧ y = -2) then 4 else 3⟩]

def inputs (marked : Bool) (m : ℕ) : List Feed :=
  if m = 4 then [] else
  let offer := marked && m == 0
  plainInputs m ++ (if offer then specialInputs else []) ++ blockInputs marked m ++
    (if offer then finals else [])

def threshold (marked : Bool) (m : ℕ) : ℤ := if !marked && m == 1 then -2 else -1

def switched (old next : Gaps) : Gaps := (if old.isEmpty then 3 else 5) :: next.tail

def seed (m : ℕ) (r : Record) (f : Feed) (k : ℕ) : Option Record :=
  if m = 3 then
    if k = 0 then some ⟨f.a.tail,f.b.tail,3,2-f.price⟩
    else if f.a.length = 2 ∧ (k = 1 ∨ k = 7) then some ⟨[],f.b.tail,k,4-f.price⟩
    else if f.b.length = 2 ∧ (k = 2 ∨ k = 6) then some ⟨f.a.tail,[],k,4-f.price⟩
    else none
  else if crossed m != crossed f.mode then
    if r.a.headD 0 % 2 = 1 ∨ r.b.headD 0 % 2 = 1 then none
    else some ⟨switched r.a f.a,switched r.b f.b,r.face,r.value-f.price⟩
  else some ⟨r.a ++ f.a,r.b ++ f.b,r.face,r.value-f.price⟩

/-- Up to four moves. A 12-bit digit of zero ends the path.
Truncating a longer path is safe since its result must still suffice. -/
def follow : ℕ → Record → ℕ → Option Record
  | 0,r,_ => some r
  | n+1,r,w =>
    if w%4096 = 0 then some r else
    (move r (w%4096-1)).bind fun s => follow n s (w/4096)

def run (m : ℕ) (r : Record) (f : Feed) (w : ℕ) : Option Record :=
  (seed m r f (w%8)).bind fun s => follow 4 s (w/8)

def attempt (s : Node) (f : Feed) (w : ℕ) : Option Record :=
  s.rows[w%16]?.bind fun r => run s.mode r f (w/16)

end SquareFold.Replay
