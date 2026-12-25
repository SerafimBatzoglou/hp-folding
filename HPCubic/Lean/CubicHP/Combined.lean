module

public import CubicHP.ScoreTime
public import CubicHP.Marks

/-! Compute the actual score of each candidate, the parity cutoff and
the last branch decision in polynomial time on the bit machine. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Cost
open CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {s : U → Word}

theorem Input.parityCount (a : Input x s) (p : ℕ) :
    Num x (fun u => (color (s u) p).card) := by
  have h := a.sumH (f := fun _ i => if i % 2 = p then 1 else 0)
    (fun {_} _ {_ _} _ i =>
      ((i.mod (Num.lit _ 2)).eq (Num.lit _ p)).cond (Num.lit _ 1) (Num.lit _ 0))
  exact h.congr fun _ => by simp [color]

theorem Input.minorityCount (a : Input x s) :
    Num x (fun u => minority (s u)) := by
  have l := a.parityCount 0
  have r := a.parityCount 1
  apply ((l.cmp r).cond l r).congr
  intro u
  unfold minority
  split
  · exact (min_eq_left (by assumption)).symm
  · exact (min_eq_right (by omega)).symm

/-- One uniform polynomial stack program for the steps and another for
the score. Neither program receives a witness or a competitor as input. -/
structure Program (f : Solver) : Prop where
  bits : Writes letters (fun w => output (f w))
  value : Num letters (fun w => (f w).score)

theorem Program.timed {f : Solver} (p : Program f) : Timed f :=
  Fast.poly () (b := id) (f := fun w => output (f w)) p.bits

theorem of_paths (path : Word → Path) (valid : ∀ w, Route (path w))
    (span : ∀ w, (path w).length = w.length) (cost : Motion letters path) :
    Program (fun w => (valid w).walk (span w)) := by
  have input : Input letters id := Writes.input _
  exact ⟨cost.bits.congr fun w => ((valid w).walk_bits (span w)).symm,
    cost.score (fun w => (valid w).steps) input⟩

theorem Program.branch {f g : Solver} {p : Word → Prop} [∀ w, Decidable (p w)]
    (a : Program f) (b : Program g) (t : Test letters p) :
    Program (fun w => if p w then f w else g w) := by
  constructor
  · apply (t.branch a.bits b.bits).congr
    intro w
    split <;> rfl
  · apply (t.cond a.value b.value).congr
    intro w
    split <;> rfl

theorem Program.certify {fast pick : Solver} (a : Program fast) (b : Program pick) :
    Program (certified fast pick) := by
  have word : Input letters id := Writes.input _
  have k := word.minorityCount
  have good := Num.cmp ((Num.lit _ 199).mul (((Num.lit _ 4).mul k).add (Num.lit _ 2)))
    ((Num.lit _ 500).mul a.value)
  have guard := (k.eq (Num.lit _ 0)).or (((Num.lit _ cutoff).cmp k).or good)
  exact a.branch b guard

end Cost

def better (f g : Solver) : Solver := fun w =>
  if (f w).score ≤ (g w).score then g w else f w

theorem Cost.Program.better {f g : Solver} (a : Cost.Program f) (b : Cost.Program g) :
    Cost.Program (better f g) :=
  b.branch a (a.value.cmp b.value)

theorem better_geometric (f g : Solver)
    (h : ∀ w, cutoff ≤ minority w → Comparison (minority w) (f w).score (g w).score) :
    Geometric (better f g) := by
  intro w large
  refine ⟨f w,g w,h w large,?_⟩
  unfold better
  split <;> omega

/-- Finite search with a fixed positive budget of straight runs. -/
def pick {b : ℕ} (hb : 0 < b) : Solver := fun w =>
  (Search.maximizes hb w).1.route.walk (Search.maximizes hb w).1.span

theorem pick_program {b : ℕ} (hb : 0 < b) : Cost.Program (pick hb) := by
  have word : Cost.Input letters id := Cost.Writes.input _
  exact Cost.of_paths (Search.choose b) (fun w => (Search.maximizes hb w).1.route)
    (fun w => (Search.maximizes hb w).1.span) (word.choose b)

theorem pick_timed {b : ℕ} (hb : 0 < b) : Timed (pick hb) :=
  (pick_program hb).timed

/-- Only the geometry of the small-input witness remains. No promise is
made about the run count of the original competing fold. -/
def Routing : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ (w : Word) (s : Finset (Idx w)), s ⊆ hs w →
    s.card ≤ 5 * (cutoff - 1) + 2 → ∀ f : Fold w,
      ∃ p : Path, Candidate w b p ∧ marked f s ≤ hits w p

theorem small_program (r : Routing) : ∃ f, Cost.Program f ∧ ExactSmall f := by
  obtain ⟨b,hb,route⟩ := r
  refine ⟨pick hb,pick_program hb,exact_of_marked _ ?_⟩
  intro w s sub size f
  obtain ⟨p,c,h⟩ := route w s sub size f
  exact h.trans ((Search.maximizes hb w).2 p c)

/-- A pair of timed geometric candidates satisfying the Section 5
comparison suffices. The cutoff test and the small search are compiled here. -/
def LargePrograms : Prop :=
  ∃ m c : Solver, Cost.Program m ∧ Cost.Program c ∧
    ∀ w, cutoff ≤ minority w → Comparison (minority w) (m w).score (c w).score

theorem combined (small : Routing) (large : LargePrograms) : Target := by
  obtain ⟨f,hf,exact_f⟩ := small_program small
  obtain ⟨m,c,hm,hc,h⟩ := large
  exact reduction (better_geometric m c h) exact_f ((hm.better hc).certify hf).timed

end CubicHP.Ratio
