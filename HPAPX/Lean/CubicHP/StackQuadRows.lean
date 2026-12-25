module

public import CubicHP.StackQuadRequest

/-! Bound every layer by the square of the given dyadic width times the record length. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Quad

open NPComplete.CookLevin
variable {A U R : Type} {k : U → R} {x : U → Tape}

variable {D : Jobs A} {a : U → A} {i j : U → ℕ}

def layer (D : Jobs A) (a : A) (i : ℕ) :=
  List.ofFn fun j : Fin (4^i) => D.answer (D.node a i j.val)

theorem layerBound (D : Jobs A) (a : A) (i : ℕ) (h : i ≤ D.level a) :
    (tableBits (layer D a i)).length ≤
      2*((2^D.level a)^2) + 1 + ((2^D.level a)^2)*(2*(D.input a).length+1) := by
  have le : (layer D a i).length ≤ (2^D.level a)^2 := by
    rw [layer,List.length_ofFn,← Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 4) h
  have e := records_bound (layer D a i) (D.input a).length (by
    intro y m
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact (D.short _).trans (D.fits ..))
  rw [tableBits,pairBits_length,unary_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
    (e.trans (Nat.mul_le_mul_right _ le))

theorem rowCount (c : Count k x (fun u => 2^D.level (a u)))
    (b : Count k x i) (le : ∀ u, i u ≤ D.level (a u)) :
    Count k x (fun u => 4^i u) := by
  have t := b.pow2 (Coding.within c.bound
    (fun u => Nat.pow_le_pow_right (by decide) (le u)))
  apply (t.pow 2).congr
  intro u
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

theorem layerSpace (c : Count k x (fun u => 2^D.level (a u)))
    (inp : Fast k x (fun u => D.input (a u))) :
    RangeBound k x (fun u => D.level (a u)) (fun u i => tableBits (layer D (a u) i)) := by
  intro r
  have two := Count.const k x 2
  have m := c.pow 2
  obtain ⟨P,e⟩ := (((two.mul m).succ).add (m.mul (two.mul (Count.len inp)).succ)).bound r
  exact ⟨P,fun u key i h => (layerBound D (a u) i h).trans (e u key)⟩

end CubicHP.Machine.Stack.Quad
