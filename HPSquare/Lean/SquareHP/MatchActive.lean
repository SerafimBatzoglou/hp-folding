module

public import SquareHP.Trigger
public import SquareHP.Trapping

/-! The activation load forces the same outer slot. The two boundary
    intervals give an explicit perimeter upper bound. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan.Trigger
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l j i a : ℕ} {h : Program.Block l} {r o : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem demand (rows : (o = 0 ∧ r = 1) ∨ (o = 4 ∧ r = 3)) (big : 3 ≤ P.z l j) :
    4*(P.z l j : ℤ) < 4 + (P.program.intervalLength f low h o i : ℤ) +
      P.program.intervalLength f low h 2 i := by
  have load : (P.z l j : ℤ)^2 - P.z l j ≤ (P.program.intra (l+r.val) (P.place l a) : ℤ) := by
    rw [P.active_step h T.valid T.pos r]
    have e : P.activation l r.val j = (P.z l j)^2+118+2*P.rise+2 := by
      rcases rows with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    rw [e,← Nat.cast_pow]
    omega
  have side : 3 ≤ (P.z l j : ℤ) := by omega
  rcases rows with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.program.interval_test f low h (a := 0) (c := 2) (by decide) (by decide) T.held side load
  · have z := P.program.interval_test f low h (a := 2) (c := 4) (by decide) (by decide)
      T.held side load
    omega

theorem recovered (rows : (o = 0 ∧ r = 1) ∨ (o = 4 ∧ r = 3))
    (scale : P.size.ordinaryMass + 3 ≤ (P.z l j : ℤ)) :
    (P.program.grid f low h o).Holds i (P.place l a) := by
  by_contra no
  have p := P.size.mass_pos
  have := T.demand rows (by omega)
  have := T.center
  have := T.allowed o (M := 0) (fun u => False.elim (no u))
  omega

theorem perimeter (rows : (o = 0 ∧ r = 1) ∨ (o = 4 ∧ r = 3)) :
    4 + (P.program.intervalLength f low h o i : ℤ) +
      P.program.intervalLength f low h 2 i ≤
      4*(P.z l j : ℤ) + 2*P.rise + 2*P.size.ordinaryMass + 8 := by
  have e : P.activation l o.val j = 4*(P.z l j+1)+2*P.rise-118 := by
    rcases rows with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have := T.allowed o (M := 4*(P.z l j+1)+2*P.rise) (by intro; omega)
  have := T.center
  omega

theorem in_strip {x y : P.program.Entry f} (U : P.program.Brackets f x y)
    (mobile : l = 10) {b : ℕ} (off : b ≤ 2) :
    (P.program.localCell f low h T.held.1 off).region ⊆ (U.trap low).region := by
  obtain ⟨left,right⟩ := P.size.activation_inside h T.valid T.pos
  subst l
  exact U.trapped low h T.held left right off

end SquareHP.Rails.Size.Plan.Trigger
