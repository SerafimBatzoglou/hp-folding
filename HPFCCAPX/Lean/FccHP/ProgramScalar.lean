module

public import FccHP.ProgramRaw

/-! Read fields from computed words and compile a binary scalar operation by composing total machines. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem Output.field (p : Output src a) (j : ℕ) :
    Value src (fun s => get (a s) j) := by
  obtain ⟨w⟩ := Series.compile (F := fun x => unaries (get x.2 j))
    (Series.unary (root (const home j)) (by decide)) (by decide) (by decide)
  exact p.apply ⟨w.unary⟩

theorem Output.strip (p : Output src a) : Output src (fun s => Keep.strip (a s)) := by
  obtain ⟨w⟩ := Series.compile (F := fun x => Keep.strip x.2)
    (Keep.strip_word home) (by decide) (by decide)
  exact p.apply ⟨w.unary⟩

theorem Output.fields (p : Output src (fun s => endpoint (i s) (j s))) :
    Value src i ∧ Value src j :=
  ⟨(p.field 0).congr (fun _ => (Port.decode _ _).1),
   (p.field 1).congr (fun _ => (Port.decode _ _).2)⟩

theorem constant (src : S → Data) (n : ℕ) : Value src (fun _ => n) := by
  obtain ⟨w⟩ := Series.compile (F := fun _ => unaries n)
    (Series.unary (const home n) (by decide)) (by decide) (by decide)
  exact (input src).apply ⟨w.unary⟩

theorem single (n : ℕ) : get (unaries n) 0 = n := by
  simpa using Port.head n []

theorem Value.op (p : Value src i) (r : Value src j) (f : ℕ → ℕ → ℕ) {k : ℕ}
    (e : Num home k (fun s => f (get (home.u s) 0) (get (home.a s) 0))) (b : k < 50) :
    Value src (fun s => f (i s) (j s)) := by
  have w := Series.machine (F := fun x => unaries (f (get x.1 0) (get x.2 0)))
    (Series.unary e b) (by omega) (by decide)
  exact (p.word.pair r.word w).congr (fun s => by simp only [single])

end FccHP.Program
