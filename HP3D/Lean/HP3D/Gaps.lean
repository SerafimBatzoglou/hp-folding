module

public import HP3D.Counts

/-! Actual numbers of P's between successive hydrophobics.
The first and last residue of a core are both H, possibly the same one. -/
@[expose] public section
namespace HP3D
open FccHP Letter

abbrev Gaps := List ℕ
def core : Gaps → Word
  | [] => [H]
  | k :: a => H :: (List.replicate k P ++ core a)

@[simp] theorem head_core (a : Gaps) : (core a).head? = some H := by cases a <;> rfl

def positives : Gaps → ℕ
  | [] => 0
  | k :: a => (if k = 0 then 0 else 1) + positives a

def longs : Gaps → ℕ
  | [] => 0
  | k :: a => (if 2 ≤ k then 1 else 0) + longs a

def starts : Bool → Gaps → ℕ
  | _, [] => 0
  | prev, k :: a => (if prev = false ∧ k ≠ 0 then 1 else 0) + starts (k != 0) a

def groups := starts false

/-- A window test that vanishes on PPP can count a long P gap by its two ends. -/
theorem long_gap (t : Test) (zero : t (some P) P (some P) = 0)
    (k : ℕ) (a : Gaps) :
    tally t (some H) (List.replicate (k+2) P ++ core a) =
    t (some H) P (some P) + (t (some P) P (some H) + tally t (some P) (core a)) := by
  have mid (n : ℕ) :
      tally t (some P) (List.replicate (n+1) P ++ core a) =
      t (some P) P (some H) + tally t (some P) (core a) := by
    induction n with
    | zero => simp [tally_cons]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, tally_cons, ih]
      simp [List.replicate_succ,zero]
  rw [List.replicate_succ, List.cons_append, tally_cons, mid]
  simp [List.replicate_succ]

theorem gap_tally (t : Test) (zero : t (some P) P (some P) = 0)
    (p : Option Letter) (k : ℕ) (a : Gaps) :
    tally t p (core (k :: a)) =
      match k with
      | 0 => t p H (some H) + tally t (some H) (core a)
      | 1 => t p H (some P) + (t (some H) P (some H) + tally t (some P) (core a))
      | _+2 => t p H (some P) + (t (some H) P (some P) +
          (t (some P) P (some H) + tally t (some P) (core a))) := by
  rw [core,tally_cons]
  match k with
  | 0 => simp
  | 1 => simp [tally_cons]
  | n+2 =>
    rw [long_gap t zero]
    simp [List.replicate_succ]

theorem h_core_aux (p) (a : Gaps) : tally hydrophobic p (core a) = a.length + 1 := by
  induction a generalizing p with
  | nil => simp [core, tally_cons, hydrophobic]
  | cons k a ih =>
    rw [gap_tally _ (by rfl)]
    match k with
    | 0 | 1 | _+2 => simp [ih, hydrophobic, Nat.add_comm]

theorem runs_core_aux (p) (a : Gaps) :
    tally begins p (core a) = (if p = some H then 0 else 1) + positives a := by
  induction a generalizing p with
  | nil => simp [core,tally_cons,begins,positives]
  | cons k a ih =>
    rw [gap_tally _ (by rfl)]
    match k with
    | 0 | 1 | _+2 => simp [ih, begins, positives]

theorem marks_core_aux (p) (a : Gaps) :
    tally marks p (core a) = (if p = some P then 1 else 0) + 2 * positives a := by
  induction a generalizing p with
  | nil => simp [core,tally_cons,marks,crosses,positives]
  | cons k a ih =>
    rw [gap_tally _ (by rfl)]
    match k with
    | 0 => simp [ih, marks, crosses, positives]
    | 1 | _+2 => simp [ih, marks, crosses, positives]; omega

theorem doubles_core_aux (p) (a : Gaps) :
    tally doubles p (core a) + longs a + starts (decide (p = some P)) a = 2 * positives a := by
  induction a generalizing p with
  | nil =>
    cases p with
    | none => rfl
    | some c => cases c <;> rfl
  | cons k a ih =>
    have h := ih (some H)
    have q := ih (some P)
    simp only [reduceCtorEq, Option.some.injEq, decide_false, decide_true] at h q
    rw [gap_tally _ (by rfl)]
    match k with
    | 0 | 1 | _+2 =>
      by_cases hp : p = some P <;> simp [doubles, crosses, hp, positives, longs, starts] <;> omega

@[simp] theorem h_core (a : Gaps) : (hs (core a)).card = a.length + 1 := by
  rw [h_tally, h_core_aux]

@[simp] theorem runs_core (a : Gaps) : runs (core a) = 1 + positives a := by
  rw [runs_tally, runs_core_aux]
  rfl

@[simp] theorem marks_core (a : Gaps) : marksCount (core a) = 2 * positives a := by
  rw [marks_tally, marks_core_aux]
  simp

theorem doubles_core (a : Gaps) :
    doubleCount (core a) + longs a + groups a = 2 * positives a := by
  rw [doubles_tally]
  exact doubles_core_aux none a

theorem charged_identity {a : Gaps} (f : Fold (core a)) :
    f.deficit + 4 * f.score + 2 * positives a + 3 * (groups a + longs a) =
    20 * (a.length + 1) + 4 := by
  have e := f.budget
  rw [marks_core, h_core, runs_core] at e
  have d := doubles_core a
  omega

end HP3D
