module

public import FccHP.OnGrid

/-! An unmatched strand gets a straight private line. Its Y
coordinate uses its position in the fixed list of strands. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}

structure Spare (B : ℤ) (i : ℕ) (S : Strand w) : Prop where
  sy : S.start = (0,15*B+i,0)
  fy : S.finish = ((w.length:ℤ)-1,15*B+i,0)
  long : 2 ≤ w.length
  shape : ∀ x, cart x ∈ S.walk.occupied →
    0 ≤ x.1 ∧ x.1 < (w.length:ℤ) ∧ x.2.1 = 15*B+i ∧ x.2.2 = 0
  room : ∀ z ∈ S.walk.occupied, ∃ x, cart x = z ∧ Room B x

theorem straight_line (big : 0 < B) {i : ℕ} (small : (i:ℤ) < 10*B)
    (long : 2 ≤ w.length) (short : (w.length:ℤ) ≤ 10*B) :
    ∃ S : Strand w, Spare B i S := by
  let z := 15*B+i
  let f : Fold w :=
    ⟨fun j => cart (j.val,z,0),fun _ => lattice _,
      fun _ _ e => Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst (cart_inj e))),
      fun j s e => by
        have h := xstep j.val z 0
        rw [show (j.val : ℤ)+1 = s.val by omega] at h
        exact h⟩
  have pins : f.Pins (cart (0,z,0)) (cart ((w.length:ℤ)-1,z,0)) := by
    refine ⟨by omega,?_,?_⟩
    · intro j e
      simp [f,e]
    · intro j e
      exact congrArg (fun x => cart (x,z,0)) (show (j.val:ℤ) = (w.length:ℤ)-1 by omega)
  refine ⟨⟨f,_,_,pins⟩,rfl,rfl,long,?_,?_⟩
  · intro x h
    obtain ⟨j,e⟩ := Fold.mem_occupied.mp h
    have eq : ((j.val : ℤ),z,0) = x := cart_inj e
    rw [← eq]
    dsimp [z]
    omega
  · intro x h
    obtain ⟨j,rfl⟩ := Fold.mem_occupied.mp h
    refine ⟨(j.val,z,0),rfl,?_⟩
    dsimp [Room,z]
    omega

theorem short_enough {xs : List (Tag (period bits))}
    (bound : xs.length ≤ limit bits p) :
    (((seven bits pos).strand xs).length:ℤ) ≤ 10*size bits p g := by
  have cap1 : 1 ≤ cap bits := by unfold cap base; omega
  let N := period bits*p
  have visits : xs.length ≤ 2*N := by unfold limit at bound; unfold N; omega
  have le := ((seven bits pos).strand_length xs).trans
    (Nat.mul_le_mul visits (by omega : 2*cap bits+1 ≤ 3*cap bits))
  rw [Nat.mul_mul_mul_comm] at le
  unfold size
  unfold N at le
  omega

end FccHP.Stack
