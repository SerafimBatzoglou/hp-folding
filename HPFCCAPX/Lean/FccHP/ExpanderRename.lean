module

public import FccHP.ExpanderProduct

/-! Transport both vertices and ports by explicit bijections. The
contraction inequality is preserved without changing the constant. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

def rename (e : X ≃ Y) (d : I ≃ J) (P : Equiv.Perm (X × I)) :=
  (e.prodCongr d).permCongr P

omit [Fintype X] [Fintype Y] in
theorem walk_rename (e : X ≃ Y) (d : I ≃ J) (P : Equiv.Perm (X × I))
    (f : Y → ℚ) (x : X) :
    walk (rename e d P) f (e x) = walk P (fun x => f (e x)) x := by
  symm
  apply Fintype.expect_equiv d
  intro i
  change f (e (P (x,i)).1) = f (rename e d P ((e.prodCongr d) (x,i))).1
  rw [rename,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem change_energy (e : X ≃ Y) (f : Y → ℚ) :
    energy (fun x => f (e x)) = energy f :=
  avg_equiv e (fun y => (f y)^2)

theorem rename_contracts (e : X ≃ Y) (d : I ≃ J) {P : Equiv.Perm (X × I)}
    {b : ℚ} (h : Contracts P b) : Contracts (rename e d P) b := by
  intro f t
  rw [← change_energy e,← change_energy e f]
  simp only [walk_rename]
  exact h _ ((avg_equiv e f).trans t)

end FccHP.Expander
