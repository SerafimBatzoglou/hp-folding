module

public import FccHP.ClauseBest
public import FccHP.TorusScan

/-! One assignment per formula from a fold of one binary word.
The same decoder serves all perfectly satisfiable prefixes. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)}

abbrev parts (len : Fin J → ℕ) (i : Fin J) := 6*len i
abbrev triples (len : Fin J → ℕ) (i : Fin J) := 21*len i

def schemes (A : ∀ i, Formula (vars i) (len i)) (i : Fin J) :
    Torus.Scheme (parts len i) (triples len i) := scheme (A i)

abbrev sizes (len : Fin J → ℕ) := Torus.sizeAt (parts len) (triples len)
abbrev names (len : Fin J → ℕ) := Torus.namesAt (parts len) (triples len)

def candidates (A : ∀ i, Formula (vars i) (len i)) (r : ℕ)
    (c : Selection (total r (sizes len))) (i : Fin J) :=
  pick (A i) (fun j => decode (A i)
    (Torus.recoverScan (schemes A i) (localPack r (sizes len) c i j)))

def Guarantee (A : ∀ i, Formula (vars i) (len i)) (K r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (sizes len) (names len))
  let G := repeated r (Torus.graphs (schemes A))
  let w := (G.family code).word big.bits_pos
  w.length ≤ wordCoeff r * (population r (sizes len) (names len)+total r (sizes len)+1)^2 ∧
  ∀ f : Fold w,
    let result := G.decode code big.bits_pos f.coord
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, Satisfiable (A k)) →
        K*(failures (A i) (candidates A r result i)).card < len i

theorem project (bd : ∀ i, Bounded (A i) B) (pos : 1 ≤ B) (big : Large r)
    (h : Torus.Projections (schemes A) (6*B*K) r big) : Guarantee A K r big := by
  obtain ⟨hsize,dec⟩ := h
  refine ⟨hsize,?_⟩
  intro f result a b hf ratio i sat
  have good (k : Fin J) (l : k ≤ i) : Torus.solvable (schemes A k) := perfect (sat k l)
  obtain ⟨j,small⟩ := (dec f).2 a b hf ratio i good
  have t := relative_loss (F := A i) ((dec f).1 i j) (bd i) pos small
  unfold candidates
  apply lt_of_le_of_lt (Nat.mul_le_mul_left K (pick_bound _ _ j))
  rw [Torus.recoverScan_eq (schemes A i) (localPack r (sizes len) result i j)]
  exact t

theorem formula_family (A : ∀ i, Formula (vars i) (len i)) (hJ : 0 < J) (valid : ∀ i, 0 < len i)
    (bd : ∀ i, Bounded (A i) B) (pos : 1 ≤ B) (K u : ℕ) :
    Guarantee A K (parameter J (5688*(6*B*K)) u) (parameter_ok J (5688*(6*B*K)) u).1 := by
  have large (i) : 0 < parts len i := Nat.mul_pos (by decide) (valid i)
  exact project bd pos _ (Torus.matching_family (schemes A) hJ large
    (fun i => full (A i)) (fun i => bounded (A i)) _ u)

end FccHP.Clause
