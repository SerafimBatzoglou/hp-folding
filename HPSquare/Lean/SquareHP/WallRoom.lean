module

public import SquareHP.ActiveRoom

/-! The same dense-box estimate applies to the wall, using the three
    actual bridge lengths and the two global brackets in arbitrary folds. -/
@[expose] public section
namespace SquareHP.Rails.Size

namespace Program.Brackets
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {x y : B.Entry f} (U : B.Brackets f x y) (low : 672*(s.ceiling-f.score) < s.mobile)
include U

theorem bridge_bounds {r d : ℕ} (a : r ≤ 2)
    (steps : ∀ i, B.intra r i = if i = s.baseLink then d else 118) :
    (d : ℤ) ≤ ((U.wall low).length r : ℤ) ∧
      ((U.wall low).length r : ℤ) ≤ d + s.ordinaryMass := by
  let p := B.post f x r
  let q := B.post f y r
  have rp : B.lineNo p = r := (B.aligned f).row _ U.first r (by omega) (by omega)
  have rq : B.lineNo q = r := (B.aligned f).row _ U.last r (by omega) (by omega)
  have w : s.width r = s.guards := by unfold width; split_ifs <;> omega
  have lt : B.loc p < s.guards/2 := U.left r (by omega)
  have gt : s.width r - s.guards/2 ≤ B.loc q := U.right r (by omega)
  have start : B.loc p ≤ s.baseLink := by unfold baseLink; omega
  have stop : s.baseLink < B.loc q := by unfold baseLink; omega
  have len := B.loc_bound q
  rw [rq] at len
  let I := Finset.Ico (B.loc p) (B.loc q)
  have mem : s.baseLink ∈ I := Finset.mem_Ico.mpr ⟨start,stop⟩
  have exactLen : (U.wall low).length r = ∑ i ∈ I, B.intra r i :=
    B.sum_length (x := p) (y := q) rp rq (by omega)
  have lo := Finset.single_le_sum (f := B.intra r) (fun _ _ => Nat.zero_le _) mem
  rw [steps,ite_eq_left rfl] at lo
  have upper (i) (_ : i ∈ I) : B.intra r i ≤ 118 + if i = s.baseLink then d else 0 := by
    rw [steps]
    split <;> omega
  have hi := Finset.sum_le_sum upper
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left mem,Finset.sum_const,smul_eq_mul] at hi
  have size : I.card ≤ s.largest := by
    have := (s.bounds r).2
    rw [show I = Finset.Ico (B.loc p) (B.loc q) from rfl,Nat.card_Ico]
    omega
  unfold ordinaryMass
  omega

end Program.Brackets

namespace Plan
variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  {x y : P.program.Entry f}

theorem wall_room (U : P.program.Brackets f x y) :
    ∃ D, (U.wall low).Room D 1 P.S (P.size.ordinaryMass+2) := by
  have a := U.bridge_bounds low (r := 0) (d := 3*P.S) (by decide) (fun _ => rfl)
  have b := U.bridge_bounds low (r := 1) (d := P.S^2) (by decide) (fun _ => rfl)
  have c := U.bridge_bounds low (r := 2) (d := P.S) le_rfl (fun _ => rfl)
  have := P.legal_S.1
  have := P.size.mass_pos
  refine Program.Cell.room3 (U.wall low) 0 1 2 rfl rfl rfl rfl
    (by omega) (by omega) (by omega) ?_
  rw [← Nat.cast_pow]
  exact b.1

end Plan
end SquareHP.Rails.Size
