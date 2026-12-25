module
public import TriAPX.SourceChoice

/-! The final implication of the PTAS reduction. Here the formulas
for the tests and the witness recovery procedure are explicit inputs.
No assurance about an unsatisfiable test's candidates is needed. -/
@[expose] public section
namespace TriAPX.Source.Task
open Patch
variable {α : Type} (Q : Task α) (r : Ratio) {R : ℕ} (G : GapParameters)
  (B : Batch (r.steps R)) (read : ∀ j, Assignment (B.v j) → Option α)

def options (f : Fold (G.batchWord B)) : List (Option α) :=
  (List.ofFn fun j => List.ofFn fun c => read j (G.candidate B f j c)).flatten

theorem included (f : Fold (G.batchWord B)) (j : Fin (r.steps R))
    (c : Fin ((G.weights (r.steps R)).copies B.m j)) :
    read j (G.candidate B f j c) ∈ options r G B read f :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨c,rfl⟩⟩

def convert (f : Fold (G.batchWord B)) : α := Q.select (options r G B read f)

theorem feasibleOutput (f : Fold (G.batchWord B)) :
    Q.valid (Q.convert r G B read f) = true :=
  (Q.initial r _).1

theorem transfer (alg : Q.coarse R) (degree : ∀ j, (B.F j).Bounded G.d)
    (complete : ∀ j : Fin (r.steps R), (∃ z, Q.hits r j.val z) →
      ∃ a, failures (B.F j) a = ∅)
    (recover : ∀ j : Fin (r.steps R), (∃ z, Q.hits r j.val z) →
      ∀ a, G.g*(failures (B.F j) a).card < B.m j →
        ∃ y, read j a = some y ∧ Q.hits r j.val y)
    (f : Fold (G.batchWord B)) (near : Approx f 1 (G.weights (r.steps R)).denom) :
    Q.achieves r (Q.convert r G B read f) := by
  apply Q.guarantee r alg
  intro j h
  obtain ⟨z,v,u⟩ := h
  have sat : ∀ i, i ≤ j → ∃ a, failures (B.F i) a = ∅ :=
    fun i l => complete i ⟨z,v,r.earlier u l⟩
  obtain ⟨c,e⟩ := G.good B degree f near j sat
  obtain ⟨y,b,p⟩ := recover j ⟨z,v,u⟩ _ e
  exact ⟨y,b ▸ included r G B read f j c,p⟩

end TriAPX.Source.Task
