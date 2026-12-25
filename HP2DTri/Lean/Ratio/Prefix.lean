module
public import Ratio.Trace
public import Ratio.Range

/-! Prefixes are encoded with a leading one and one base-four digit
per flag. A path record references one shorter path and a concrete edge.
The checker derives a graph path for each record by strong induction. -/
@[expose] public section
namespace Ratio.Prefix
open Pack

def digit : Flag → ℕ
  | .zero => 0
  | .short => 1
  | .long => 2

def push (u : ℕ) (k : Flag) := 4*u + digit k
def code (w : Flags) := w.foldl push 1

theorem snoc (w : Flags) (k : Flag) : code (w ++ [k]) = push (code w) k := by
  rw [code,List.foldl_append]; rfl

theorem positive (w : Flags) : 0 < code w := by
  induction w using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton u k ih => rw [snoc,push];omega

theorem big (u : Flags) (k : Flag) : 1 < code (u ++ [k]) := by
  rw [snoc,push]
  have := positive u
  omega

theorem inj : Function.Injective code := by
  intro u v eq
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v k => exact ((big v k).ne eq).elim
  | append_singleton u k ih =>
    cases v using List.reverseRecOn with
    | nil => exact ((big u k).ne eq.symm).elim
    | append_singleton v l =>
      rw [snoc,snoc,push,push] at eq
      cases k <;> cases l <;> simp only [digit] at eq <;> try omega
      all_goals rw [ih (v := v) (by omega)]

def stop (z : ℕ) := field z 0 13
def score (z : ℕ) := field z 13 8
def word (z : ℕ) := field z 21 64
def parent (z : ℕ) := field z 85 19
def edge (z : ℕ) := field z 104 18

def extend (p z : ℕ) : Bool :=
  let e := book.data (edge z)
  decide (edge z < book.count) &&
  Nat.beq (Offer.src e) (stop p) &&
  Nat.beq (Offer.dst e) (stop z) &&
  Nat.beq (score z) (score p + Offer.credit e) &&
  Nat.beq (word z) (push (word p) (kind (Offer.tag e)))

def test (d : Row) (i : ℕ) : Bool :=
  let z := d i
  if i = 0 then Nat.beq (stop z) 0 && Nat.beq (score z) 0 && Nat.beq (word z) 1
  else decide (parent z < i) && extend (d (parent z)) z

def Sound (z : ℕ) :=
  ∃ u : Flags, code u = word z ∧ mobile.Path 0 u (stop z) (score z)

theorem step {p z : ℕ} (h : Sound p) (e : extend p z) : Sound z := by
  obtain ⟨u,eq,path⟩ := h
  simp only [extend,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at e
  obtain ⟨⟨⟨⟨ok,start⟩,last⟩,reward⟩,label⟩ := e
  let k := kind (Offer.tag (book.data (edge z)))
  let v := Offer.credit (book.data (edge z))
  have one : mobile.edge (stop p) k (stop z) v := ⟨_,ok,start,rfl,last,rfl⟩
  refine ⟨u++[k],by rw [snoc,eq,label],?_⟩
  rw [reward]
  exact path.append (show mobile.Path (stop p) [k] (stop z) v by
    simpa using Graph.Path.cons one (Graph.Path.nil (G := mobile) (stop z)))

theorem sound {d : Row} {n : ℕ} (h : Pack.Valid (test d) id n) (i : ℕ) (hi : i < n) :
    Sound (d i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have a : test d i := h i hi
    by_cases e : i = 0
    · simp only [test,ite_eq_left e,Bool.and_eq_true,Nat.beq_eq] at a
      obtain ⟨⟨left,pts⟩,key⟩ := a
      refine ⟨[],key.symm,?_⟩
      rw [left,pts]
      exact .nil _
    · simp only [test,ite_eq_right e,Bool.and_eq_true,decide_eq_true_eq] at a
      exact step (ih _ a.1 (by omega)) a.2

end Ratio.Prefix
