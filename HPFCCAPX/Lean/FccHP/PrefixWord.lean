module

public import FccHP.CopyExtract

/-! For a family of graphs, one FCC word gives, from any sufficiently
accurate fold, near-perfect packings for every perfectly packable prefix. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding Graded Seven
variable {r J C D : ℕ} {size nv : Fin J → ℕ}

theorem prefix_word (G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i))
    (hJ : 0 < J) (pos : ∀ i, 0 < size i)
    (degree : ∀ i, Copies Finset.univ (G i).vertex D) (bound : D ≤ 36)
    (big : Large r) (margin : 4*C < r) (ok : ∀ i < J, r^exponent (i+1) ≤ 2^r) :
    let code := Tape.encode big (population r size nv)
    let w := ((repeated r G).family code).word big.bits_pos
    w.length ≤ wordCoeff r * (population r size nv + total r size+1)^2 ∧
    ∀ f : Fold w,
      let result := (repeated r G).decode code big.bits_pos f.coord
      (∀ i j, (G i).Packing (localPack r size result i j)) ∧
      ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
        ∀ i, (∀ k ≤ i, (G k).Perfect) →
          ∃ j, C*(size i-(localPack r size result i j).size) < size i := by
  obtain ⟨len,dec⟩ := threshold_word big hJ pos (repeated r G)
    (repeated_copies r degree) bound margin ok
  refine ⟨len,?_⟩
  intro f
  refine ⟨fun i j => local_packing (G := G) (r := r) (dec f).1 i j,?_⟩
  intro a b approx ratio i good
  obtain ⟨c,h,miss⟩ := pack_prefix r good
  exact extract_copy (G := G) (r := r) (i := i) (dec f).1 ((dec f).2 a b approx ratio i c h miss)

end FccHP.Tripartite
