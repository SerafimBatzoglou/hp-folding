module

public import SquareFold.BlockTransfer

/-! Average the two insertion rules over the cuts. All sums are
integer half contacts. A unit backbone edge costs two. -/
@[expose] public section
namespace SquareFold

namespace Cuts

def bill (A B : Finset ℤ) (base block : ℤ × ℤ → ℤ) (c : ℤ) :=
  (∑ p ∈ A ×ˢ B with label A B p = c, base p) +
  (∑ p ∈ A ×ˢ B with destination A B p = c, block p)

theorem average {A B : Finset ℤ} {base block : ℤ × ℤ → ℤ} {T : ℤ}
    (d : Disjoint A B) (h : ∀ c ∈ cuts A B, bill A B base block c ≤ T) :
    (∑ p ∈ A ×ˢ B, base p) + (∑ p ∈ A ×ˢ B, block p) ≤ T * size A B := by
  have r := Finset.sum_le_sum h
  unfold bill at r
  rw [Finset.sum_add_distrib,(aggregate d base).1,(aggregate d block).2,
    Finset.sum_const,nsmul_eq_mul,cuts_card,Nat.cast_add,mul_comm] at r
  exact r

end Cuts

namespace Units
open SquareHP Large Cuts
variable {w : Word} (rev : Bool) (s t : Finset (Idx w))

theorem apart_arms (d : Disjoint s t) : Disjoint (armA rev s) (armB rev t) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h := head_mem hx
  rw [armB,reflected] at hy
  have g := head_mem hy
  rw [Y,reflected,show -1-(-1-x)=x by omega] at g
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp g
  exact Finset.disjoint_left.mp d hi (coord_inj rev e ▸ hj)

def net (bonus : ℤ × ℤ → ℤ) (p : ℤ × ℤ) : ℤ :=
  price rev s t p - 2*(touches rev s t p : ℤ) + bonus p

def insertion (r : ℤ) (p : ℤ × ℤ) : ℤ :=
  let a := outY rev s t p.1
  let b := outX rev s t p.2
  2*(min a b : ℕ) + r * (live a * live b : ℕ)

def perCut (v r : ℤ) (bonus : ℤ × ℤ → ℤ) : Prop :=
  ∀ c ∈ cuts (armA rev s) (armB rev t),
    bill (armA rev s) (armB rev t) (net rev s t bonus) (insertion rev s t r) c ≤ 2*v+1

theorem net_sum (bonus : ℤ × ℤ → ℤ) :
    ∑ p ∈ grid rev s t, net rev s t bonus p =
      2*(units s:ℤ)*units t + (s.card:ℤ)*t.card - 2*(edges s t).card +
        ∑ p ∈ grid rev s t, bonus p := by
  unfold net
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,base_total,edge_total]
  simp

theorem insertion_sum (r : ℤ) :
    ∑ p ∈ grid rev s t, insertion rev s t r p =
      2*(runPairs (lengthsX rev s t) (lengthsY rev s t) : ℤ) +
      r*((lengthsX rev s t).length:ℤ)*(lengthsY rev s t).length := by
  unfold insertion
  dsimp only
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum]
  unfold grid lengthsX lengthsY
  rw [← block_sum,← block_count,Nat.cast_mul,mul_assoc]

theorem price_bound {v r : ℤ} {bonus : ℤ × ℤ → ℤ}
    (d : Disjoint s t) (h : perCut rev s t v r bonus) :
    (∑ p ∈ grid rev s t, bonus p) +
      2*(runPairs (lengthsX rev s t) (lengthsY rev s t) : ℤ) +
      r*((lengthsX rev s t).length:ℤ)*(lengthsY rev s t).length ≤ K s t v := by
  have a := average (apart_arms rev s t d) h
  rw [← grid,net_sum,insertion_sum,size,cardA,cardB] at a
  unfold K
  linarith only [a]

end Units
end SquareFold
