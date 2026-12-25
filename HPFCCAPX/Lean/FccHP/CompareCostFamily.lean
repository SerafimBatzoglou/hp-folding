module

public import FccHP.CompareCostSelect

/-! A single polynomial-time algorithm for arbitrary input tapes and any query from the fixed list. It also works on the original source strings. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

theorem generate {p : S → Input} (u : Output src (fun s => (p s).pack))
    {j : S → Fin K} (q : Value src (fun s => (j s).val))
    (h : 1 < R) {L : ℕ} (pos : 0 < L) :
    Output src (fun s => GraphTape.encode ((query R (j s).val (p s)).tests L)) := by
  have g : Code src (Number.fin K) j := q
  refine select g (fun i s => GraphTape.encode ((query R i.val (p s)).tests L)) ?_
  intro i
  exact GateTape.post (machine h i.val pos) p u

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem fromSource (h : 1 < R) (K : ℕ) {L : ℕ} (pos : 0 < L) :
    ∃ f, Fast f ∧ ∀ (u : Data) (i : Fin K),
      f (Batch.request i.val u) = GraphTape.encode ((query R i.val (A.input u)).tests L) := by
  obtain ⟨a,b⟩ := Batch.setup (id : Data → Data) (fun _ => K)
  have w := a.apply (Keep.source A)
  obtain ⟨f,g,e⟩ := generate (S := Batch.Items (fun _ : Data => K)) (K := K) (p := fun x => A.input x.1) w (j := fun x => x.2) b h pos
  exact ⟨f,g,fun u i => e ⟨u,i⟩⟩

open Threshold

theorem planned (h : 1 < R) :
    let K := count A.b (level A.b A.lower R)
    ∃ f, Fast f ∧ ∀ (u : Data) (w : P.valid u) (i : Fin K),
      let p := A.source w
      let plan := (p.val.obj.presents p.val.mode p.val.baseline p.property.2).plan h K
      f (Batch.request i.val u) =
        GraphTape.encode (Materialize.amplify (plan.C i).source (Compare.target 16)) := by
  intro K
  obtain ⟨f,g,e⟩ := fromSource A h K (Compare.target_positive 16)
  refine ⟨f,g,fun u w i => ?_⟩
  dsimp only
  rw [Materialize.amplify_eq]
  exact e u i

end FccHP.CompareCost
