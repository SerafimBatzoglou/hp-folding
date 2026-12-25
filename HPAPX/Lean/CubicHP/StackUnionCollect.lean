module

public import CubicHP.StackBlockTable

/-! Enumerate recovered witnesses in the precise threshold and copy order of the reduction. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {i : ∀ u, Fin (J (k u))} {c : ∀ u, Fin (count (r (k u)) (s u) (i u))}
    {e : ∀ u, Fin (s u (i u))}

variable {p : ∀ u, Finset (EdgeTriple (Threshold.total (r (k u)) (s u)))}

open BinarySource

def collect {m : ℕ} {w : Fin m → ℕ} (b : ℕ)
    (L : ∀ j, Graph (w j)) (D : ∀ j, Finset (EdgeTriple (w j)) → Candidate)
    (z : Finset (EdgeTriple (total b w))) :=
  (List.finRange m).flatMap fun j => List.ofFn fun l => D j (unpack b L z j l)

def Decoder (k : U → Factor) (x : U → Tape) {n : U → ℕ} {s : ∀ u, Fin (n u) → ℕ}
    (D : ∀ u j, Finset (EdgeTriple (s u j)) → Candidate) : Prop :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w)))
    (q : ∀ w, Finset (EdgeTriple (s (f w) (j w)))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (j w).val) →
    Fast (fun w => k (f w)) z (fun w => Graphs.triangles (q w)) →
    Fast (fun w => k (f w)) z (fun w => binary (D (f w) (j w) (q w)))

theorem Sizes.collect {D : ∀ u j, Finset (EdgeTriple (s u j)) → Candidate}
    (a : Sizes k x J r s) (d : Decoder k x D)
    (m : Fast k x (fun u => Graphs.triangles (p u))) :
    Table k x (fun u => (Unions.collect (r (k u)) (G u) (D u) (p u)).map binary) := by
  simp only [Unions.collect,List.map_flatMap,List.map_ofFn,Function.comp_def]
  apply Table.blocks a.rows.len
  intro W f z j src idx
  apply Table.ofFn ((a.take f src).copies (i := j) idx)
  intro V g y l base num
  have init := base.trans (src.pull g)
  have t : Count _ _ (fun v => (j (g v)).val) := base.trans (idx.pull g)
  have bits := (a.take (f ∘ g) init).project (G := fun v => G (f (g v)))
    (p := fun v => p (f (g v))) (i := fun v => j (g v)) (c := l) t num (init.trans (m.pull (f ∘ g)))
  exact d V (f ∘ g) y (fun v => j (g v))
    (fun v => unpack (r (k (f (g v)))) (G (f (g v))) (p (f (g v))) (j (g v)) (l v)) init t bits

end CubicHP.Machine.Stack.Unions
