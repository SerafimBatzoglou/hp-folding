module

public import CubicHP.Filled

/-! Convert occupied rails into a bound on the actual contact deficit,
    including all terminal and cap corrections. -/
@[expose] public section
namespace CubicHP.Build
open Spell
variable {w : Word} {f : Fold w} {n : ℕ} {s : Finset Index} {x : ℤ} {t : Strand}

theorem Filled.score (h : Filled f n s x t.gates) (cap : Capped w) :
    f.deficit + (5*weight t + (t.gates.length+1)) * (protectedRails n s).card ≤
      5*(hs w).card + (mids w).card := by
  let A := planes x (core t.gates) ×ˢ protectedRails n s
  let B := thick x (core t.gates) ×ˢ protectedRails n s
  have sub : A ⊆ hydros f := by
    intro y m
    obtain ⟨p,q⟩ := Finset.mem_product.mp m
    exact (mem_hydros f).mpr (h _ p _ (rail_neighbors q).1)
  have sub' : B ⊆ hydros f := by
    intro y m
    obtain ⟨p,q⟩ := Finset.mem_product.mp m
    exact sub (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp p).1,q⟩)
  have bound := contact_budget f cap A B sub sub'
    (fun _ m => h.five (Finset.mem_product.mp m).1 (Finset.mem_product.mp m).2)
    (fun _ m => h.six (Finset.mem_product.mp m).1 (Finset.mem_product.mp m).2)
  dsimp only [A,B] at bound
  rw [Finset.card_product,Finset.card_product,core_planes] at bound
  rw [Nat.add_mul,← Nat.add_assoc,Nat.mul_assoc 5]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (core_thick t.gates x)) _).trans bound

theorem filled_arithmetic {d g j m a p : ℕ}
    (score : d + (5*a+(m+1))*p ≤ 5*(8*g*a+4*g) + 8*g*(m+1))
    (loss : 8*g ≤ p + 40*j + 480*g.sqrt) (size : a ≤ 33*(m+1)) (holes : j ≤ g) :
    d ≤ 100000*(m*g.sqrt+j*m+g) := by
  have eq : 5*(8*g*a+4*g) + 8*g*(m+1) = (5*a+(m+1))*(8*g)+20*g := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm 5 (8*g),Nat.mul_comm (m+1) (8*g),
      Nat.mul_comm (5*a) (8*g)]
    omega
  rw [eq] at score
  have paid := Nat.mul_le_mul_left (5*a+(m+1)) loss
  rw [Nat.add_assoc p,Nat.mul_add] at paid
  have le := Nat.mul_le_mul_right (40*j+480*g.sqrt)
    (show 5*a+(m+1) ≤ 166*(m+1) by omega)
  rw [Nat.mul_assoc 166,Nat.add_mul m 1,Nat.one_mul,Nat.mul_add m,
    Nat.mul_left_comm m 40,Nat.mul_left_comm m 480,Nat.mul_comm m j] at le
  have := Nat.sqrt_le_self g
  omega

end CubicHP.Build
