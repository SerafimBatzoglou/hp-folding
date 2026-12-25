module

public import CubicHP.StackCascadeStates

/-! Compute the radix digit required by one child and specify the local symbol program. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open NPComplete.CookLevin CubicHP.Code Ratios
variable {U : Type} {k : U → Factor} {x : U → Tape} {g i j : U → ℕ} {B : ℕ}

def SymbolProgram (B : ℕ) : Prop :=
  ∀ (U : Type) (k : U → Factor) (x : U → Tape) (i : U → ℕ)
    (v : ∀ u, Alphabet (radius B (k u)) (i u+1))
    (q : ∀ u, Fin (ports (radius B (k u)) (i u))),
    Fast k x (fun u => request (k u)) →
    Count k x i →
    Count k x (fun u => scale (radius B (k u)) (i u)) →
    Count k x (fun u => (q u).val) →
    Fast k x (fun u => List.ofFn (v u)) →
    Fast k x (fun u => List.ofFn (Coded.labels B (k u) (i u) (v u,q u)))

open Amplify

theorem parameter (B : ℕ) (t : Fast k x (fun u => request (k u))) :
    Count k x (fun u => radius B (k u)) :=
  parameter_call (Q threshold) 36 B t

theorem digitFast (t : Fast k x (fun u => request (k u))) (a : Count k x g)
    (b : Count k x i) (c : Count k x j)
    (p : ∀ u, i u < height (radius B (k u)) (g u)) :
    Count k x (fun u => (digit (radius B (k u)) (i u) (j u)).val) := by
  have r := parameter B t
  have base := ((Count.const _ _ 2).mul r).pow2 (Count.of_key _ _ (fun v => 2^(2*radius B v)))
  have ports := portCount r a b (fun u => large B (k u)) base p
  have block := spanCount r a b (fun u => large B (k u)) base (fun u => (p u).le)
  exact (c.div block (fun _ => span_pos _ _)).modulo ports (fun _ => Nat.two_pow_pos _)

end CubicHP.Machine.Stack.Coding
