module

public import SquareFold.DirectedPass
public import SquareFold.ReplayCheck

/-! Directed histories keep the physical arms fixed. Mode 3 starts
the list, 0 places the center on the left and 1 on the right. -/
@[expose] public section
namespace SquareFold.Directed
open Replay (Record Feed Node Gaps root start covers Ticket every each)

def price (d e : ℤ) (pair : Bool) : ℤ :=
  if pair then 4 else if d = 1 then 2 else if d = 3 ∧ e = 3 then 1 else 3

def label (left : Bool) (d e : ℤ) (pair : Bool) : Feed :=
  let ys := e :: if pair then [2] else []
  if left then ⟨0,[d],ys,price d e pair⟩ else ⟨1,ys,[d],price d e pair⟩

def inputs (m : ℕ) : List Feed :=
  if m = 3 then
    [label true 4 4 false,label true 4 4 true,label false 4 4 false,label false 4 4 true]
  else
    let a := label (m == 0)
    let b := label (m != 0)
    [a 4 4 false,a 4 4 true,a 4 2 true,b 1 3 false,b 1 5 false,b 3 3 false,
      b 3 5 false,b 1 3 true,b 3 3 true]

def merge (old next : Gaps) : Gaps :=
  (next.headD 0 + if old.isEmpty then 0 else 2) :: next.tail

def seed (m : ℕ) (r : Record) (f : Feed) (k : ℕ) : Option Record :=
  if m = 3 then Replay.seed 3 r f k
  else if m = f.mode then some ⟨r.a ++ f.a,r.b ++ f.b,r.face,r.value-f.price⟩
  else if Replay.span r.a % 2 = 0 ∧ Replay.span r.b % 2 = 0 then
    some ⟨merge r.a f.a,merge r.b f.b,r.face,r.value-f.price⟩
  else none

def run (m : ℕ) (r : Record) (f : Feed) (w : ℕ) :=
  (seed m r f (w%8)).bind fun z => follow 3 z (w/8)

def attempt (s : Node) (f : Feed) (w : ℕ) :=
  s.rows[w%32]?.bind fun r => run s.mode r f (w/32)

def promise (s : Node) (f : Feed) (r : Record) (w : ℕ) : Bool :=
  match attempt s f w with
  | some z => covers z r
  | none => false

def transition (bank : List Node) (s : Node) (f : Feed) (t : Ticket) : Bool :=
  match bank[t.1]? with
  | none => false
  | some u => u.mode == f.mode && every (promise s f) u.rows t.2

def checkNode (bank : List Node) (s : Node) (ts : List Ticket) : Bool :=
  (s.rows.any fun r => decide (-1 ≤ r.value)) && every (transition bank s) (inputs s.mode) ts

def checkedBank (bank : List Node) (ts : List (List Ticket)) : Bool :=
  bank.head? == some root && every (checkNode bank) bank ts

inductive Legal : List Feed → ℕ → Prop where
  | nil : Legal [] 3
  | add {fs m f} : Legal fs m → f ∈ inputs m → Legal (f::fs) f.mode

inductive Path : List Feed → ℕ → Record → Prop where
  | nil : Path [] 3 start
  | add {fs m f r z t} (w : ℕ) : Path fs m r → run m r f w = some z →
      covers z t = true → Path (f::fs) f.mode t

def Supported (fs : List Feed) (s : Node) : Prop := ∀ r ∈ s.rows, Path fs s.mode r

variable {fs : List Feed} {s : Node} {f : Feed} {z r : Record} {w : ℕ}

theorem advance (h : Supported fs s) (a : attempt s f w = some z)
    (e : covers z r = true) : Path (f::fs) f.mode r := by
  unfold attempt at a
  cases g : s.rows[w%32]? with
  | none => simp [g] at a
  | some t =>
    rw [g,Option.bind_some] at a
    exact .add _ (h t (List.mem_of_getElem? g)) a e

theorem promise_ok (h : Supported fs s) (p : promise s f r w = true) :
    Path (f::fs) f.mode r := by
  unfold promise at p
  split at p
  · exact advance h ‹_› p
  contradiction

def Closed : Prop :=
  ∀ {fs m}, Legal fs m → ∃ r, Path fs m r ∧ -1 ≤ r.value

theorem sound {bank : List Node} {ts : List (List Ticket)}
    (ok : checkedBank bank ts = true) : Closed := by
  obtain ⟨root_mem,all⟩ := Bool.and_eq_true_iff.mp ok
  have good {u : Node} (h : u ∈ bank) : ∃ cert, checkNode bank u cert = true :=
    each all h
  have inv {l m} (a : Legal l m) : ∃ u ∈ bank, u.mode = m ∧ Supported l u := by
    induction a with
    | nil =>
      have member : root ∈ bank := List.mem_of_mem_head? (by
        rw [beq_iff_eq.mp root_mem]; simp)
      refine ⟨root,member,rfl,?_⟩
      intro r h
      simp only [root,List.mem_singleton] at h
      subst r
      exact .nil
    | @add fs m f _ legal ih =>
      obtain ⟨s,hs,rfl,supp⟩ := ih
      obtain ⟨cert,pass⟩ := good hs
      obtain ⟨t,tr⟩ := each (Bool.and_eq_true_iff.mp pass).2 legal
      unfold transition at tr
      split at tr
      · contradiction
      rename_i u e
      obtain ⟨eq,sat⟩ := Bool.and_eq_true_iff.mp tr
      have align := beq_iff_eq.mp eq
      refine ⟨u,List.mem_of_getElem? e,align,?_⟩
      intro r hr
      obtain ⟨w,hw⟩ := each sat hr
      rw [align]
      exact promise_ok supp hw
  intro fs m a
  obtain ⟨s,hs,rfl,supp⟩ := inv a
  obtain ⟨_,test⟩ := good hs
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).1
  exact ⟨r,supp _ hr,of_decide_eq_true e⟩

end SquareFold.Directed
