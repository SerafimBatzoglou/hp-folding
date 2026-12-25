module

public import FccHP.ProtectProximity

/-! Conditional on explicit tester specifications, one fold supplies
verified witnesses at all indices of a feasible prefix. The decoder
always verifies every reported solution, including outside the prefix. -/
@[expose] public section
namespace FccHP.Protect
open Test.Symbols Coding Graded Seven Tripartite
variable {J r w d L : ℕ} {symbols tests lengths : Fin J → ℕ}
  {Y : ∀ i, Fin (symbols i) → Type} {E : ∀ i, Codec (Y i) d}
  {A : ∀ i, Checks (Y i) (tests i) w}
  {p : ∀ i, Inputs (Y i) (lengths i)} {accept : ∀ i, Bits (lengths i) → Bool}

def candidates (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (p : ∀ i, Inputs (Y i) (lengths i)) (accept : ∀ i, Bits (lengths i) → Bool)
    (r : ℕ) (result : Selection (total r (Test.sizesAt tests (w*d)))) (i : Fin J) :=
  recoverValid (accept i) (view (p i) (solutions E A r result i))

def Guarantee (E : ∀ i, Codec (Y i) d) (A : ∀ i, Checks (Y i) (tests i) w)
    (p : ∀ i, Inputs (Y i) (lengths i)) (accept : ∀ i, Bits (lengths i) → Bool)
    (r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (Test.sizesAt tests (w*d)) (Test.namesAt tests (w*d)))
  let G := repeated r (Torus.graphs (Clause.schemes (Test.expanded (systems E A))))
  let word := (G.family code).word big.bits_pos
  word.length ≤ Test.coefficient J (w*d) r * ((∑ i, tests i)+1)^4 ∧
  ∀ f : Fold word,
    let result := G.decode code big.bits_pos f.coord
    let answers := candidates E A p accept r result
    (∀ i x, answers i = some x → accept i x = true) ∧
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, Yes (accept k)) → ∃ x, answers i = some x ∧ accept i x = true

theorem project (pos : ∀ i, 0 < lengths i) (h : ∀ i, Tester (A i) (p i) (accept i) L)
    (big : Large r) (input : Test.Symbols.Guarantee E A (32*L) r big) :
    Guarantee E A p accept r big := by
  obtain ⟨sz,dec⟩ := input
  refine ⟨sz,?_⟩
  intro f result answers
  refine ⟨fun i x e => safe e,?_⟩
  intro a b approx ratio i yes
  have ok (k : Fin J) (l : k ≤ i) : Solvable (A k) := (h k).solvable (pos k) (yes k l)
  exact (h i).recovery (pos i) (yes i le_rfl) (dec f a b approx ratio i ok)

theorem from_testers (E : ∀ i, Codec (Y i) d) (hJ : 0 < J) (valid : ∀ i, 0 < tests i)
    (pos : ∀ i, 0 < lengths i) (h : ∀ i, Tester (A i) (p i) (accept i) L) (u : ℕ) :
    Guarantee E A p accept (parameter J (Test.target (w*d) (32*L)) u)
      (parameter_ok J (Test.target (w*d) (32*L)) u).1 :=
  project pos h _ (symbol_family E A hJ valid _ u)

end FccHP.Protect
