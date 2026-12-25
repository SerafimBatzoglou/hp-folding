module

public import FccHP.PolyCostRule

/-! The complete instance transformation is polynomial-time at every requested factor. It agrees with the single binary word specification on every valid source instance. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

theorem stage (big : Large r) : PathCost.Stage big := by
  intro S src n i p q e a h z b
  let m := fun s => width r (i s)
  refine write (f := fun s => Tape.rule big (i s) (a s,z s))
    (HeightCost.widthCost big p q (fun s => (e s).le)) ?_
  obtain ⟨u,v⟩ := Batch.setup src m
  let g := fun x : Batch.Items m => x.1
  exact ruleBit big (reindex p g u) (reindex q g u) (fun x => e (g x))
    (fun x => a (g x)) (GateTape.post h g u) (fun x => z (g x))
    (reindex b g u) (fun x => x.2) v

theorem access (big : Large r) : WordPrint.Access big := PathCost.access (stage big)

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem encoder (v : 1 < R) :
    ∃ f, Nonempty (TM0ComputableInPolyTime id id f) ∧
      ∀ u, P.valid u → f u = A.instanceMap v u :=
  PathCost.encoder A (fun _ => stage) v

end FccHP.PolyCost
