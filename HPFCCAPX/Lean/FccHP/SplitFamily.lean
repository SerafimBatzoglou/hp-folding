module

public import FccHP.SplitSize

/-! One-word formula theorem with an explicit expansion premise.
The next construction must discharge that premise on every variable. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)} {R : ∀ i, Wiring (len i) D}

abbrev copyVars (len : Fin J → ℕ) (i : Fin J) := len i*3

def family (A : ∀ i, Formula (vars i) (len i)) (R : ∀ i, Wiring (len i) D)
    (i : Fin J) : Formula (copyVars len i) (lengths D len i) := build (A i) (R i)

def assignments (A : ∀ i, Formula (vars i) (len i)) (R : ∀ i, Wiring (len i) D)
    (r : ℕ) (c : Selection (total r (sizes (lengths D len)))) (i : Fin J) :=
  vote (A i) (pull (len i) (candidates (family A R) r c i))

def Guarantee (A : ∀ i, Formula (vars i) (len i)) (R : ∀ i, Wiring (len i) D)
    (K r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (sizes (lengths D len)) (names (lengths D len)))
  let G := repeated r (Torus.graphs (schemes (family A R)))
  let w := (G.family code).word big.bits_pos
  w.length ≤ coefficient J D r * ((∑ i, len i)+1)^4 ∧
  ∀ f : Fold w,
    let result := G.decode code big.bits_pos f.coord
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, Satisfiable (A k)) →
        K*(failures (A i) (assignments A R r result i)).card < len i

theorem project (hJ : 0 < J) (valid : ∀ i, 0 < len i) (loc : ∀ i, Local (A i) (R i))
    (exp : ∀ i, Expands (A i) (R i)) (big : Large r)
    (h : Clause.Guarantee (family A R) ((1+6*D)*K) r big) : Guarantee A R K r big := by
  obtain ⟨hsize,dec⟩ := h
  refine ⟨hsize.trans (word_bound big hJ valid D),?_⟩
  intro f result a b hf ratio i sat
  have good (k : Fin J) (l : k ≤ i) : Satisfiable (family A R k) := satisfiable (loc k) (sat k l)
  have small := dec f a b hf ratio i good
  unfold lengths count at small
  rw [Nat.mul_assoc] at small
  exact lt_of_le_of_lt (Nat.mul_le_mul_left K (recovery (exp i) _))
    (Nat.lt_of_mul_lt_mul_left small)

def target (D K : ℕ) := 5688*(6*(1+6*D)*((1+6*D)*K))

theorem with_expansion (hJ : 0 < J) (valid : ∀ i, 0 < len i)
    (loc : ∀ i, Local (A i) (R i)) (exp : ∀ i, Expands (A i) (R i)) (K u : ℕ) :
    Guarantee A R K (parameter J (target D K) u) (parameter_ok J (target D K) u).1 := by
  have large (i) : 0 < lengths D len i :=
    Nat.mul_pos (show 0 < 1+6*D by omega) (valid i)
  exact project hJ valid loc exp _ (formula_family (family A R) hJ large
    (fun i => bounded (A i) (R i)) (by omega) _ u)

end FccHP.Clause.Split
