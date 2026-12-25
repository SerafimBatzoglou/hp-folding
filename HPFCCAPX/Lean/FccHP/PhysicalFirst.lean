module

public import FccHP.PhysicalGrid

/-! The option equality for any requested side is a bounded earlier-match test. Failed prediction gives no match anywhere. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}


theorem lookup_iff (D : Family bits N M) (u : 0 < bits) (x : ℕ → Site)
    (i : Inner M N) (t : Test) (j : Side M N) :
    D.lookup u x i ⟨0,u⟩ t = some j ↔ hitTest D u x i t j ∧
      ∀ y, rank y < rank j → ¬hitTest D u x i t y := by
  let p := fun w => D.sides.contains u 0 (Family.gap bits N M)
    (calendar bits u (cut (⟨0,u⟩ : Fin bits) t)) x w
  change (projected D u x i t).bind (fun w => (Seven.grid (2*M) N).find? (p w)) = some j ↔ _
  unfold hitTest
  cases projected D u x i t with
  | none => simp
  | some w =>
    simp only [Option.bind_some,Option.some.injEq,exists_eq_left']
    exact first _ _

theorem allCells {H : ∀ s, Cell (g s) (p s) → Prop}
    (a : Value src g) (b : Value src p)
    (f : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
      ∀ j : ∀ x, Cell (g (z x)) (p (z x)), Value r (fun x => (j x).1.val) →
      Value r (fun x => (j x).2.val) → Holds r (fun x => H (z x) (j x))) :
    Holds src (fun s => ∀ i, H s i) := by
  have m : Rows src (fun s i => ∀ j, H s (i,j)) := by
    constructor
    intro X r z u i q
    refine Rows.all (H := fun x j => H (z x) (i x,j)) ?_ (reindex b z u)
    constructor
    intro Y t l v j w
    exact f (fun y => z (l y)) (GateTape.post u l v) (fun y => (i (l y),j y)) (reindex q l v) w
  exact (m.all a).iff fun _ => Prod.forall.symm
end FccHP.Physical
