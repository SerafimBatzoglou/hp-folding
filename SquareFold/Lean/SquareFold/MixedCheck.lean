module

public import SquareFold.DirectedCheck

/-! One arm consists of separated centers. On the partner arm a
spacing-two cluster may contain one singleton anywhere among doubles.
This is the center specialization of the S83 closure. -/
@[expose] public section
namespace SquareFold.Mixed
open Replay (Feed Gaps Ticket every each)
open SquareFold.Directed (Path Supported promise promise_ok)

def label (left : Bool) (d e : ℤ) (pair : Bool) : Feed :=
  { Directed.label left d e pair with price := if pair then 4 else 3 }

def seen (old : Bool) (f : Feed) : Bool :=
  let ys := if f.mode = 0 then f.b else f.a
  ys.length == 1 || (ys.head? == some 2 && old)

def inputs (m : ℕ) (old : Bool) : List Feed :=
  if m = 3 then Directed.inputs 3
  else
    let a := label (m == 0)
    let b := label (m != 0)
    [a 4 4 false,b 3 3 false] ++
      (if old then [] else [a 4 2 false]) ++ [a 4 4 true,b 3 3 true,a 4 2 true]

abbrev State := Replay.Node × Bool

def root : State := (Replay.root,false)

def transition (bank : List State) (s : State) (f : Feed) (t : Ticket) : Bool :=
  match bank[t.1]? with
  | none => false
  | some u => (u.1.mode == f.mode && u.2 == seen s.2 f) && every (promise s.1 f) u.1.rows t.2

def checkNode (bank : List State) (s : State) (ts : List Ticket) : Bool :=
  (s.1.rows.any fun r => decide (-1 ≤ r.value)) &&
    every (transition bank s) (inputs s.1.mode s.2) ts

def valid (bank : List State) (ts : List (List Ticket)) : Bool :=
  bank.head? == some root && every (checkNode bank) bank ts

inductive Legal : List Feed → ℕ → Bool → Prop where
  | nil : Legal [] 3 false
  | add {fs m old f} : Legal fs m old → f ∈ inputs m old →
      Legal (f::fs) f.mode (seen old f)

def Closed : Prop :=
  ∀ {fs m old}, Legal fs m old → ∃ r, Path fs m r ∧ -1 ≤ r.value

theorem sound {bank : List State} {ts : List (List Ticket)} (ok : valid bank ts = true) :
    Closed := by
  obtain ⟨root_mem,all⟩ := Bool.and_eq_true_iff.mp ok
  have good {s : State} (h : s ∈ bank) : ∃ cert, checkNode bank s cert = true := each all h
  have inv {fs m old} (a : Legal fs m old) :
      ∃ s ∈ bank, s.1.mode = m ∧ s.2 = old ∧ Supported fs s.1 := by
    induction a with
    | nil =>
      have member : root ∈ bank := List.mem_of_mem_head? (by
        rw [beq_iff_eq.mp root_mem]; simp)
      refine ⟨root,member,rfl,rfl,?_⟩
      intro r h
      simp only [root,Replay.root,List.mem_singleton] at h
      subst r
      exact .nil
    | @add fs m old f _ legal ih =>
      obtain ⟨s,hs,rfl,rfl,supp⟩ := ih
      obtain ⟨cert,pass⟩ := good hs
      obtain ⟨t,tr⟩ := each (Bool.and_eq_true_iff.mp pass).2 legal
      unfold transition at tr
      split at tr
      · contradiction
      rename_i u e
      obtain ⟨eq,sat⟩ := Bool.and_eq_true_iff.mp tr
      obtain ⟨md,pr⟩ := Bool.and_eq_true_iff.mp eq
      have align := beq_iff_eq.mp md
      refine ⟨u,List.mem_of_getElem? e,align,beq_iff_eq.mp pr,?_⟩
      intro r hr
      obtain ⟨w,hw⟩ := each sat hr
      rw [align]
      exact promise_ok supp hw
  intro fs m old a
  obtain ⟨s,hs,rfl,rfl,supp⟩ := inv a
  obtain ⟨_,test⟩ := good hs
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).1
  exact ⟨r,supp _ hr,of_decide_eq_true e⟩

end SquareFold.Mixed
