module
public import TriAPX.Triples

/-! Read the integral upper bound from the literal binary word. With
an even number of triples the doubled deficit is exactly twice the loss. -/
@[expose] public section
namespace TriAPX
open Finset

def ceiling (w : Word) : ℕ := (4*(hs w).card-(starts w).card)/2

theorem Fold.score_le_ceiling {w : Word} (f : Fold w) (cap : Isolated w) : f.score ≤ ceiling w := by
  have := f.score_blocks cap
  unfold ceiling
  omega

theorem optimum_ceiling {w : Word} (cap : Isolated w) : optimum w ≤ ceiling w := by
  have := optimum_blocks cap
  unfold ceiling
  omega

namespace Triples
variable {α : Type} [Fintype α] (B : Triples α)

theorem starts_count : (starts B.word).card = 3*Fintype.card α := by
  rw [B.spelling.start_count,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

theorem h_count : (hs B.word).card = ∑ a, (2*B.tag a+3) := by
  rw [B.spelling.hydrophobic,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]
  change 2*B.label (a,0)+1+(2*B.label (a,1)+1)+(2*B.label (a,2)+1) = _
  simp [label]
  omega

theorem h_bound {b : ℕ} (tags : ∀ a, B.tag a ≤ b) :
    (hs B.word).card ≤ Fintype.card α * (2*b+3) := by
  rw [B.h_count]
  calc
    _ ≤ ∑ _ : α, (2*b+3) := sum_le_sum fun a _ => by have := tags a; omega
    _ = _ := by simp

theorem linear {b : ℕ} (tags : ∀ a, B.tag a ≤ b) :
    ceiling B.word ≤ Fintype.card α * (4*b+6) := by
  have h := B.h_bound tags
  have t : Fintype.card α * (4*b+6) = 2*(Fintype.card α * (2*b+3)) := by ring
  unfold ceiling
  omega

theorem loss (even : Even (Fintype.card α)) (f : Fold B.word) :
    deficit f = 2*(ceiling B.word-f.score) := by
  obtain ⟨k,eq⟩ := even
  have a := deficit_eq f B.spelling.isolated
  have t := B.starts_count
  unfold ceiling
  omega

end Triples

def tripleCount (n N q : ℕ) :=
  22*(200*n)+2*(N+q+2*(100*n))+8*(N+95*n)

theorem tripleCount_even (n N q : ℕ) : Even (tripleCount n N q) := by
  refine ⟨11*(200*n)+(N+q+2*(100*n))+4*(N+95*n),?_⟩
  unfold tripleCount
  omega

theorem tripleCount_bound {n N q : ℕ} (ne : 1 ≤ n) (c : N ≤ 147*n) (r : q ≤ 47*n+1) :
    tripleCount n N q ≤ 7126*n := by
  unfold tripleCount
  omega

def upperRate (b : ℕ) := 8000*(4*b+6)
def releaseRate (b : ℕ) := 8*(4*b+6)

theorem Triples.upper {α : Type} [Fintype α] (B : Triples α) {n N q b : ℕ}
    (size : Fintype.card α = tripleCount n N q) (tags : ∀ a, B.tag a ≤ b)
    (ne : 1 ≤ n) (c : N ≤ 147*n) (r : q ≤ 47*n+1) :
    ceiling B.word ≤ upperRate b*n := by
  have := tripleCount_bound ne c r
  apply (B.linear tags).trans
  calc
    _ ≤ (8000*n)*(4*b+6) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold upperRate; ring

end TriAPX
