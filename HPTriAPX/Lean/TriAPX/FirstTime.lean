module
public import TriAPX.PassTime

/-! The first witness of any decidable tile predicate with a uniform
test. The proof uses the same first witness as the explicit list. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem ShortLength.first (h : ShortLength k x n) (p : ∀ u, Tile (n u) → Prop)
    [∀ u, DecidablePred (p u)] (ok : ∀ u, ∃ v, p u v)
    (test : ∀ (W : Type) (f : W → U) (z : W → Tape) (v : ∀ w, Tile (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => serial (v w)) →
      Check (fun w => k (f w)) z (fun w => p (f w) (v w))) :
    Count k x (fun u => serial (Code.first (p u))) := by
  apply Count.locate (fun u => lex q (n u)) (fun u => Code.first (p u)) h.tiles
  intro W f z v src idx
  have a := test W f z v src idx
  have b := Check.all (fun w => lex q (n (f w)))
    (fun w j => p (f w) j → serial (v w) ≤ serial j)
    (h.pull src).tiles (by
      intro V g y j t i
      have d := Pins.count_from idx t
      exact (test V (f ∘ g) y j (t.trans (src.pull g)) i).imp (Check.le d i))
  exact (a.and b).bit (fun w => decide_eq_true_iff.trans (first_iff (ok (f w)) (v w)))

theorem ShortLength.short (h : ShortLength k x n) :
    Count k x (fun u => serial (Code.short (n u))) := by
  apply h.first (fun _ => Pass)
  · intro u
    obtain ⟨y,p⟩ := exists_sync (n u)
    exact ⟨y,(pass_iff _).mpr p⟩
  intro W f z v src idx
  exact (h.pull src).pass (v := v) idx

end TriAPX.Program
