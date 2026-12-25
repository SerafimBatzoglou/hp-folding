module

public import FccHP.TestAlphabet

/-! Single-word guarantee for indexed systems with variable-specific
finite alphabets and a fixed number of bits per symbol. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

namespace Symbols
open Coding Graded Seven Tripartite
variable {J K r d : ℕ} {symbols tests : Fin J → ℕ}
  {Y : ∀ i, Fin (symbols i) → Type} {E : ∀ i, Codec (Y i) d}
  {A : ∀ i, Checks (Y i) (tests i) w}

abbrev widths (symbols : Fin J → ℕ) (d : ℕ) (i : Fin J) := symbols i*d

def systems (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (i : Fin J) : System (widths symbols d i) (tests i) (w*d) := flatten (E i) (A i)

def solutions (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (r : ℕ) (result : Selection (total r (sizesAt tests (w*d)))) (i : Fin J) :=
  decode (E i) (assignments (systems E A) r result i)

def Guarantee (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (K r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (sizesAt tests (w*d)) (namesAt tests (w*d)))
  let G := repeated r (Torus.graphs (schemes (expanded (systems E A))))
  let word := (G.family code).word big.bits_pos
  word.length ≤ coefficient J (w*d) r * ((∑ i, tests i)+1)^4 ∧
  ∀ f : Fold word,
    let result := G.decode code big.bits_pos f.coord
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, Solvable (A k)) →
        K*(violations (A i) (solutions E A r result i)).card < tests i

theorem project (big : Large r) (h : Test.Guarantee (systems E A) K r big) :
    Guarantee E A K r big := by
  obtain ⟨sz,dec⟩ := h
  refine ⟨sz,?_⟩
  intro f result a b approx ratio i sat
  have ok (k : Fin J) (l : k ≤ i) : Satisfiable (systems E A k) :=
    (solvable (E k) (A k)).mpr (sat k l)
  unfold solutions
  rw [← same_failures]
  exact dec f a b approx ratio i ok

theorem symbol_family (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (hJ : 0 < J) (valid : ∀ i, 0 < tests i) (K u : ℕ) :
    Guarantee E A K (parameter J (target (w*d) K) u) (parameter_ok J (target (w*d) K) u).1 :=
  project _ (system_family (systems E A) hJ valid K u)

end Symbols

end FccHP.Test
