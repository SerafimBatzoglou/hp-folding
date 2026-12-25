module

public import CubicHP.StackWalkAccept

/-! Read letters and access the exact integer sites of any successfully decoded fold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

variable {U R : Type} {k : U → R} {x : U → Tape}

open Direction Clause BinarySource
variable {y : U → Candidate} {i n : U → ℕ}

variable {w : U → Word} {j : ∀ u, Idx (w u)}

def letters (s : Word) := binary (Direction.bits s)

theorem letters_word (s : Candidate) : letters (Direction.word s) = binary s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    unfold letters Direction.word Direction.bits binary at *
    fin_cases b <;> exact congrArg (List.cons _) ih

theorem word_size (a : Fast k x (fun u => letters (w u))) :
    Count k x (fun u => (w u).length) :=
  (Count.len a).congr fun _ => by simp [letters,Direction.bits]

theorem isH (a : Fast k x (fun u => letters (w u)))
    (b : Count k x (fun u => (j u).val)) :
    Fast k x (fun u => [decide (j u ∈ hs (w u))]) := by
  apply ((a.discard b).inspect (fun o => o.getD false)).congr
  intro u
  simp only [letters,binary,Direction.bits,List.head?_drop,List.getElem?_map,mem_hs,
    List.getElem?_eq_getElem (j u).isLt,Option.map_some,Option.getD_some,List.get_eq_getElem]
  cases (w u)[(j u).val] <;> rfl

structure Access (k : U → R) (x : U → Tape) {w : U → Word} (f : ∀ u, Fold (w u)) : Prop where
  atPoint : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ v, Idx (w (g v))),
    Fast (fun v => k (g v)) z (fun v => x (g v)) →
    Count (fun v => k (g v)) z (fun v => (j v).val) →
    Position (fun v => k (g v)) z (fun v => (f (g v)).pos (j v))

variable {f : ∀ u, Fold (w u)}

theorem access (a : Fast k x (fun u => binary (y u)))
    (d : ∀ u, Direction.decode (w u) (y u) = some (f u)) : Access k x f := by
  constructor
  intro W g z i src idx
  simp only [fun u => (accepted (d u)).2]
  exact point_at (w := fun v => w (g v)) (j := i) (src.trans (a.pull g)) idx

theorem Access.get (a : Access k x f) (b : Count k x (fun u => (j u).val)) :
    Position k x (fun u => (f u).pos (j u)) :=
  a.atPoint U id x j (Fast.refl k x) b

theorem Access.take {V : Type} {z : V → Tape} (a : Access k x f) (g : V → U)
    (h : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Access (fun v => k (g v)) z (fun v => f (g v)) := by
  constructor
  intro W t y i src idx
  exact a.atPoint W (g ∘ t) y i (src.trans (h.pull t)) idx

end CubicHP.Machine.Stack.Walks
