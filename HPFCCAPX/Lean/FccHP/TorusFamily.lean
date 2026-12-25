module

public import FccHP.TorusReduction
public import FccHP.GraphFamily

/-! The graph-family guarantee now applies to bounded three-dimensional
matching instances. The same fold supplies candidate matchings on all
copies, without any oracle identifying the good prefixes. -/
@[expose] public section
namespace FccHP.Torus
open Coding Graded Seven Tripartite
variable {J K r : ℕ} {n m : Fin J → ℕ}
  {M : ∀ i, Scheme (n i) (m i)}

def sizeAt (n m : Fin J → ℕ) (i : Fin J) := count (n i) (m i)
def namesAt (n m : Fin J → ℕ) (i : Fin J) := labels (n i) (m i)

def graphs (M : ∀ i, Scheme (n i) (m i)) (i : Fin J) :
    Tripartite (Fin (namesAt n m i)) (sizeAt n m i) := graph (M i)

def solvable {a b : ℕ} (S : Scheme a b) := ∃ L, Matching S L ∧ L.card = a

def Projections (M : ∀ i, Scheme (n i) (m i)) (K r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (sizeAt n m) (namesAt n m))
  let w := ((repeated r (graphs M)).family code).word big.bits_pos
  w.length ≤ wordCoeff r * (population r (sizeAt n m) (namesAt n m)+total r (sizeAt n m)+1)^2 ∧
  ∀ f : Fold w,
    let result := (repeated r (graphs M)).decode code big.bits_pos f.coord
    let returned := fun i j => recover (M i) (localPack r (sizeAt n m) result i j)
    (∀ i j, Matching (M i) (returned i j)) ∧
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, solvable (M k)) →
        ∃ j, K*(n i-(returned i j).card) < n i

theorem project (full : ∀ i, Full (M i)) (bd : ∀ i, Bounded (M i)) (big : Large r)
    (h : PrefixGuarantee (graphs M) (5688*K) r big) : Projections M K r big := by
  obtain ⟨len,dec⟩ := h
  refine ⟨len,?_⟩
  intro f
  refine ⟨fun i j => (recovery (full i) ((dec f).1 i j)).1,?_⟩
  intro a b approx ratio i yes
  have good (k : Fin J) (l : k ≤ i) : (graphs M k).Perfect := by
    obtain ⟨L,m,t⟩ := yes k l
    exact perfect_packing (full k) m t
  obtain ⟨j,small⟩ := (dec f).2 a b approx ratio i good
  exact ⟨j,relative_loss (full i) (bd i) ((dec f).1 i j) small⟩

theorem matching_family (M : ∀ i, Scheme (n i) (m i)) (hJ : 0 < J) (pos : ∀ i, 0 < n i)
    (full : ∀ i, Full (M i)) (bd : ∀ i, Bounded (M i)) (K l : ℕ) :
    Projections M K (parameter J (5688*K) l) (parameter_ok J (5688*K) l).1 := by
  have sizes (i) : 0 < sizeAt n m i := by
    have := pos i
    unfold sizeAt count
    omega
  exact project full bd _ (graph_family (graphs M) hJ sizes (fun i => degree (full i) (bd i)) _ l)

end FccHP.Torus
