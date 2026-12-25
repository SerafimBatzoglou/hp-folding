module

public import FccHP.WordPrintPadding

/-! A stream is printed by concatenating the packet words. Batch iteration handles any source-dependent strand and packet counts. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

open Format (letters)

theorem each (p : Value src n) (f : ∀ s, Fin (n s) → Data)
    (h : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j : ∀ x, Fin (n (g x)), Value r (fun x => (j x).val) →
        Output r (fun x => f (g x) (j x))) :
    Output src (fun s => Series.join (f s)) := by
  obtain ⟨a,q⟩ := Batch.setup src n
  exact Batch.each p f (h (fun x : Batch.Items n => x.1) a (fun x => x.2) q)

theorem serial (L : Alphabet N M K) (f : Fin A → List (Tag N)) :
    Series.join (fun i => letters (L.strand (f i))) = letters (L.strand (List.ofFn f).flatten) := by
  induction A with
  | zero => simp [Series.join,letters]
  | succ a ih =>
    simp only [Series.join,List.ofFn_succ,List.flatten_cons,Alphabet.strand_append]
    have h := ih (fun i => f i.succ)
    unfold Series.join at h
    rw [h]
    simp only [letters,List.map_append]

theorem rows (L : Alphabet N M K) (a : Value src g) (u : Value src p) (b : Value src d)
    (f : ∀ s, Fin (g s) → Fin (p s) → List (Tag N))
    (h : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
      ∀ i : ∀ x, Fin (g (z x)), Value r (fun x => (i x).val) →
      ∀ j : ∀ x, Fin (p (z x)), Value r (fun x => (j x).val) →
        Output r (fun x => letters (L.strand (f (z x) (i x) (j x))))) :
    Output src (fun s => padded L (d s)
      (List.ofFn fun i => (List.ofFn (f s i)).flatten)) := by
  simp only [padded,List.flatMap_def,List.map_ofFn]
  apply each a
  intro X r z v i q
  refine Output.append ?_ (pad (reindex b z v))
  refine Output.congr (each (reindex u z v)
    (fun x j => letters (L.strand (f (z x) (i x) j))) ?_) (fun x => serial L _)
  intro Y t e w j l
  exact h (z ∘ e) (GateTape.post v e w) (fun y => i (e y)) (reindex q e w) j l

end FccHP.WordPrint
