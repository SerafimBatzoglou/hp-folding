module

public import CubicHP.RowPatterns
public import CubicHP.Select

/-! Maximize over all decompositions of the physical interval word.
The table stores one number per suffix, including the empty suffix. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt

structure Pick where
  tag : ℕ
  fee : ℕ
  deriving Repr

def select (s : Stream) : List Pattern → Pick
  | [] => ⟨0,0⟩
  | p::ps =>
    let q := select s ps
    if valid p s ∧ q.fee < p.fee then ⟨p.tag,p.fee⟩ else q

/-- Share the four constant lists during evaluation. -/
def ready : Bool → Bool → List Pattern
  | false,false => catalogue false false
  | false,true => catalogue false true
  | true,false => catalogue true false
  | true,true => catalogue true true

def best (l h : Bool) (s : Stream) := select s (ready l h)

theorem best_eq (l h : Bool) (s : Stream) : best l h s = select s (catalogue l h) := by
  cases l <;> cases h <;> rfl

def Legal (l h : Bool) (s : Stream) (q : Pick) :=
  q = ⟨0,0⟩ ∨ ∃ p ∈ catalogue l h, valid p s ∧ q = ⟨p.tag,p.fee⟩

variable {l h : Bool} {s : Stream} {n : ℕ} {q : Pick}

theorem best_legal (l h : Bool) (s : Stream) : Legal l h s (best l h s) := by
  have aux (ps : List Pattern) (a : ps ⊆ catalogue l h) : Legal l h s (select s ps) := by
    induction ps with
    | nil => exact .inl rfl
    | cons p ps ih =>
      simp only [select]
      split
      next e => exact .inr ⟨p,a List.mem_cons_self,e.1,rfl⟩
      next => exact ih (fun _ b => a (List.mem_cons_of_mem _ b))
  rw [best_eq]
  exact aux _ (List.Subset.refl _)

theorem Legal.can (e : Legal l h s q) : Can l h s q.fee := by
  rcases e with rfl | ⟨_,a,g,rfl⟩
  · exact .idle _
  · exact .one (sound a g)

theorem Legal.bound (e : Legal l h s q) : q.fee ≤ 111 := by
  rcases e with rfl | ⟨_,a,_,rfl⟩
  · exact Nat.zero_le _
  · exact (fields a).2.2

theorem dominates (a : Offer l h s n) : n ≤ (best l h s).fee := by
  obtain ⟨p,m,e,rfl⟩ := complete a
  rw [best_eq]
  generalize catalogue l h = ps at *
  induction ps with
  | nil => cases m
  | cons q ps ih =>
    simp only [select]
    rcases List.mem_cons.mp m with rfl|g
    · split
      · exact le_rfl
      · simp only [e,true_and,not_lt] at *; assumption
    · have y := ih g
      split
      next t => exact y.trans t.2.le
      next => exact y

def entry (tab : List ℕ) (i : ℕ) := tab[i]?.getD 0

/-- Candidate i uses the first i+1 letters and looks i entries into
the tail table. The idle option is available on every nonempty block. -/
def bid (l h : Bool) (s : Stream) (tab : List ℕ) (i : ℕ) :=
  (best l h (s.take (i+1))).fee + entry tab i

def table (l h : Bool) : Stream → List ℕ
  | [] => [0]
  | x::xs =>
    let tab := table l h xs
    let f := bid l h (x::xs) tab
    f (Search.winner f (xs.length+1)) :: tab

def score (l h : Bool) (s : Stream) := entry (table l h s) 0
def choice (l h : Bool) (x : ℕ) (xs : Stream) :=
  Search.winner (bid l h (x::xs) (table l h xs)) (xs.length+1)

theorem length (l h : Bool) (s : Stream) : (table l h s).length = s.length + 1 := by
  induction s <;> simp_all [table]

theorem lookup (l h : Bool) (s : Stream) (i : ℕ) :
    entry (table l h s) i = score l h (s.drop i) := by
  induction s generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem chosen_le (l h : Bool) (x : ℕ) (xs : Stream) : choice l h x xs ≤ xs.length :=
  Nat.le_of_lt_succ (Search.winner_lt _ _ (Nat.succ_pos _))

theorem step (l h : Bool) (x : ℕ) (xs : Stream) :
    score l h (x::xs) = (best l h ((x::xs).take (choice l h x xs+1))).fee +
      score l h (xs.drop (choice l h x xs)) := by
  rw [← lookup]
  rfl

theorem extend (l h : Bool) (s t : Stream) (a : s ≠ []) :
    (best l h s).fee + score l h t ≤ score l h (s++t) := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    let f := bid l h (x::(xs++t)) (table l h (xs++t))
    have b : xs.length < (xs++t).length+1 := by rw [List.length_append]; omega
    have g : f xs.length ≤ score l h ((x::xs)++t) := Search.wins f b
    simpa only [f, bid, lookup, List.take_succ_cons, List.take_left, List.drop_left] using g

theorem continuation (a : Can l h s n) (t : Stream) :
    n + score l h t ≤ score l h (s++t) := by
  induction a generalizing t with
  | idle s =>
    by_cases b : s = []
    · simp [b]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) (extend l h s t b)
  | one g =>
    exact (Nat.add_le_add_right (dominates g) _).trans (extend l h _ _ (offer_nonempty g))
  | add _ _ ih ig =>
    rw [List.append_assoc,Nat.add_assoc]
    exact (Nat.add_le_add_left (ig t) _).trans (ih _)
  | lower _ g ih => exact (Nat.add_le_add_right g _).trans (ih t)

theorem optimal (a : Can l h s n) : n ≤ score l h s := by
  have e := continuation a []
  rw [List.append_nil] at e
  exact (Nat.le_add_right _ _).trans e

end CubicHP.Ratio.Frontier.Interval.Opt
