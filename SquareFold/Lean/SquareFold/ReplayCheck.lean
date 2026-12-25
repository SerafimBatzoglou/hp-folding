module

public import SquareFold.ReplayFeed

/-! A schedule witness for each retained target record. A terminal
input needs only one successful path. State lookup, path decoding,
balances, output rays and all offered inputs are checked in Lean. -/
@[expose] public section
namespace SquareFold.Replay

abbrev Ticket := ℕ × List ℕ

def every {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => check x y && every check xs ys

def promise (s : Node) (f : Feed) (r : Record) (w : ℕ) : Bool :=
  match attempt s f w with
  | some z => covers z r
  | none => false

def transition (bank : List Node) (s : Node) (f : Feed) (t : Ticket) : Bool :=
  if f.mode = 4 then
    match attempt s f t.1 with
    | some z => decide (-1 ≤ z.value)
    | none => false
  else
    match bank[t.1]? with
    | none => false
    | some u => u.mode == f.mode && every (promise s f) u.rows t.2

def stop (marked : Bool) (s : Node) :=
  s.rows.any fun r => decide (threshold marked s.mode ≤ r.value)

def checkNode (marked : Bool) (bank : List Node) (s : Node) (ts : List Ticket) : Bool :=
  stop marked s && every (transition bank s) (inputs marked s.mode) ts

def valid (marked : Bool) (bank : List Node) (ts : List (List Ticket)) : Bool :=
  bank.head? == some root && every (checkNode marked bank) bank ts

theorem each {α β : Type} {test : α → β → Bool} {xs : List α} {ys : List β}
    (ok : every test xs ys = true) {x : α} (h : x ∈ xs) : ∃ y, test x y = true := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons a l ih =>
    cases ys with
    | nil => simp [every] at ok
    | cons y r =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,p⟩
      exact ih q h

/-- Histories are stored most recent input first. -/
inductive Legal (marked : Bool) : List Feed → ℕ → Prop where
  | nil : Legal marked [] 3
  | add {fs m f} : Legal marked fs m → f ∈ inputs marked m → Legal marked (f::fs) f.mode

/-- An actual path of table moves, with optional weakening after
each input. The semantics is independent of the proposed bank. -/
inductive Path : List Feed → ℕ → Record → Prop where
  | nil : Path [] 3 start
  | add {fs m f r z t} (w : ℕ) : Path fs m r → run m r f w = some z →
      covers z t = true → Path (f::fs) f.mode t

def Supported (fs : List Feed) (s : Node) : Prop := ∀ r ∈ s.rows, Path fs s.mode r

variable {fs : List Feed} {s : Node} {f : Feed} {z r : Record} {w : ℕ}

theorem advance (h : Supported fs s) (a : attempt s f w = some z)
    (e : covers z r = true) : Path (f::fs) f.mode r := by
  unfold attempt at a
  cases g : s.rows[w%16]? with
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

def Win (marked : Bool) (fs : List Feed) (m : ℕ) :=
  ∃ r, Path fs m r ∧ threshold marked m ≤ r.value

def Closed (marked : Bool) : Prop := ∀ {fs m}, Legal marked fs m → Win marked fs m

variable {marked : Bool} {bank : List Node} {ts : List (List Ticket)}

theorem sound (ok : valid marked bank ts = true) : Closed marked := by
  obtain ⟨root_mem,all⟩ := Bool.and_eq_true_iff.mp ok
  have good {s : Node} (h : s ∈ bank) : ∃ cert, checkNode marked bank s cert = true :=
    each all h
  have canStop {fs : List Feed} {s : Node} (h : s ∈ bank) (g : Supported fs s) : Win marked fs s.mode := by
    obtain ⟨_,test⟩ := good h
    obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).1
    exact ⟨r,g _ hr,of_decide_eq_true e⟩
  have inv {l m} (a : Legal marked l m) :
      Win marked l m ∧ (m ≠ 4 → ∃ u ∈ bank, u.mode = m ∧ Supported l u) := by
    induction a with
    | nil =>
      have member : root ∈ bank := List.mem_of_mem_head? (by
        rw [beq_iff_eq.mp root_mem]; simp)
      have supp : Supported [] root := by
        intro r h
        simp only [root,List.mem_singleton] at h
        subst r
        exact .nil
      exact ⟨canStop member supp,fun _ => ⟨_,member,rfl,supp⟩⟩
    | @add fs m f _ legal ih =>
      have ne : m ≠ 4 := by rintro rfl; simp [inputs] at legal
      obtain ⟨s,hs,rfl,supp⟩ := ih.2 ne
      obtain ⟨cert,pass⟩ := good hs
      obtain ⟨t,tr⟩ := each (Bool.and_eq_true_iff.mp pass).2 legal
      unfold transition at tr
      split at tr
      · rename_i final
        split at tr
        · rename_i z e
          have same : covers z z = true := by simp [covers]
          have earned := advance supp e same
          have lo : threshold marked f.mode = -1 := by simp [threshold,final]
          exact ⟨⟨z,earned,lo ▸ of_decide_eq_true tr⟩,fun bad => (bad final).elim⟩
        contradiction
      split at tr
      · contradiction
      rename_i u e
      obtain ⟨eq,sat⟩ := Bool.and_eq_true_iff.mp tr
      have align := beq_iff_eq.mp eq
      have member := List.mem_of_getElem? e
      have cont : Supported (f::fs) u := by
        intro r hr
        obtain ⟨w,hw⟩ := each sat hr
        rw [align]
        exact promise_ok supp hw
      exact ⟨align ▸ canStop member cont,fun _ => ⟨u,member,align,cont⟩⟩
  exact fun {_ _} a => (inv a).1

end SquareFold.Replay
