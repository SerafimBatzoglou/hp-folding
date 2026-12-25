module

public import SquareHP.Room

/-! Quantitative near-square estimates for the actual activation cells. -/
@[expose] public section
namespace SquareHP.Rails.Size

theorem Program.Cell.room3 {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
    (C : B.Cell f) (l m h : ℕ) (p : C.l = l) (q : C.h = h) (a : l+1 = m) (b : m+1 = h)
    {z e : ℤ} (pos : 2 ≤ z) (margin : 0 ≤ e)
    (bound : 4 + (C.length l : ℤ) + C.length h ≤ 4*z+2*e)
    (mass : z^2 ≤ (C.length m : ℤ)) :
    ∃ D, C.Room D m z e := by
  refine C.room (by omega) (by omega) pos margin ?_ mass
  unfold Program.Cell.perimeter
  rw [p,q]
  omega

theorem Program.local_length {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
    (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Program.Block l)
    {i b : ℕ} (ok : i+1 < (B.centers f l).card) (off : b ≤ 2) (u : Fin 5) :
    (B.localCell f low h ok off).length (l+u.val) = B.intervalLength f low h u i := by
  simp only [Cell.length,localCell,Aligned.cell]
  exact B.length_eq f low h u ok

theorem Program.local_room {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
    (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Program.Block l)
    {i : ℕ} (ok : i+1 < (B.centers f l).card)
    (r t u : Fin 5) (off : r.val ≤ 2) (a : r.val+1 = t.val) (b : t.val+1 = u.val)
    {z e : ℤ} (pos : 2 ≤ z) (margin : 0 ≤ e)
    (bound : 4 + (B.intervalLength f low h r i : ℤ) + B.intervalLength f low h u i ≤ 4*z+2*e)
    (mass : z^2 ≤ (B.intervalLength f low h t i : ℤ)) :
    ∃ D, (B.localCell f low h ok off).Room D (l+t.val) z e := by
  rw [← B.local_length f low h ok off r,← B.local_length f low h ok off u] at bound
  rw [← B.local_length f low h ok off t] at mass
  exact Program.Cell.room3 (B.localCell f low h ok off) (l+r.val) (l+t.val) (l+u.val)
    rfl (by simp only [localCell,Aligned.cell]; omega) (by omega) (by omega) pos margin bound mass

namespace Plan.Trigger
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l j i a : ℕ} {h : Program.Block l} {r : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem near {b : ℕ} (off : b ≤ 2) (choice : (b = 0 ∧ r = 1) ∨ (b = 2 ∧ r = 3))
    (pos : 2 ≤ P.z l j) :
    ∃ D, (P.program.localCell f low h T.held.1 off).Room D (l+r.val) (P.z l j)
      (P.rise + P.size.ordinaryMass + 4) := by
  have a := P.size.mass_pos
  have load := T.inner_load (by rcases choice with ⟨_,p⟩|⟨_,p⟩; exact .inl p; exact .inr p)
  have mass : (P.z l j : ℤ)^2 ≤ (P.program.intervalLength f low h r i : ℤ) := by
    rw [← Nat.cast_pow]
    omega
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have step := T.perimeter (o := 0) (.inl ⟨rfl,rfl⟩)
    exact P.program.local_room f low h T.held.1 0 1 2 off (by decide) (by decide)
      (by omega) (by omega) (by omega) mass
  · have step := T.perimeter (o := 4) (.inr ⟨rfl,rfl⟩)
    exact P.program.local_room f low h T.held.1 2 3 4 off (by decide) (by decide)
      (by omega) (by omega) (by omega) mass

end Plan.Trigger
end SquareHP.Rails.Size
