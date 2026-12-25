module
public import TriAPX.WalkTime

/-! The sole geometric machine needed for the backward approximation
map. All string parsing, failed cases and candidate recovery are included. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack Program Finset
open CubicHP.Ratios Patch Source.Ternary

def DecoderTime := ∀ {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  {f : ∀ u, Fold (A u).word}, Drawing k x A → Positions k x (fun u => (f u).pos) →
    Reading k x (fun u => (A u).decode (f u))

variable {T : Task} (A : T.Approximation) (H : Hardware T)

theorem validTime (d : DecoderTime) {U : Type} {x : U → Tape} (g : U → Factor × T.Input)
    (y : U → Candidate) (src : Fast (fun u => (g u).1) x (fun u => given T.enc (g u)))
    (a : Fast (fun u => (g u).1) x (fun u => binary (y u)))
    (e : ∀ u, ∃ f, decode (Transfer.word A H (g u).1 (g u).2) (y u) = some f) :
    Fast (fun u => (g u).1) x
      (fun u => binary (convert A H (g u).1 (g u).2 (y u))) := by
  choose f t using e
  have v := ((Transfer.familyTime A H).pull src).drawing gap
  have p := coordsTime a t
  have r := d (A := fun u => combinedHost gap (Transfer.tests A H (g u))) (f := f) v p
  apply (Transfer.readTime A H g f src r).congr
  intro u
  simp only [convert,t]

theorem solution_of_decoder (d : DecoderTime) : SolutionTime A H := by
  let g := fun u : Factor × T.Query => (u.1,u.2.1)
  let w := fun u : Factor × T.Query => Transfer.word A H u.1 u.2.1
  have h := Fast.refl Prod.fst (given T.pair)
  have src : Fast Prod.fst (given T.pair) (fun u => given T.enc (g u)) :=
    h.first.pair h.second.first
  have a : Fast Prod.fst (given T.pair) (fun u => binary u.2.2) := h.second.second
  have gen := targetFast A H
  simp only [reduction] at gen
  have m : Fast Prod.fst (given T.pair) (fun u => binary (bits (w u))) :=
    src.trans (gen.pull g)
  have n := (Count.len m).congr (fun u => (binary_length (bits (w u))).trans (length (w u)))
  unfold SolutionTime
  apply (decodeTime (w := w) a n).fork
  · let S := {u : Factor × T.Query // ∃ f, decode (w u) u.2.2 = some f}
    exact validTime A H d (U := S) (fun u => g u.val) (fun u => u.val.2.2)
      (src.pull Subtype.val) (a.pull Subtype.val) (fun u => u.property)
  · let S := {u : Factor × T.Query // ¬∃ f, decode (w u) u.2.2 = some f}
    apply (seed A (i := fun u : S => u.val.2.1) (src.second.pull Subtype.val)).congr
    intro u
    have no : decode (Transfer.word A H u.val.1 u.val.2.1) u.val.2.2 = none := by
      cases e : decode (Transfer.word A H u.val.1 u.val.2.1) u.val.2.2 with
      | none => rfl
      | some f => exact False.elim (u.property ⟨f,e⟩)
    simp only [convert,no]

theorem of_decoder (d : DecoderTime) : APXHard :=
  of_solution_time fun A H => solution_of_decoder A H d

end TriAPX.Binary
