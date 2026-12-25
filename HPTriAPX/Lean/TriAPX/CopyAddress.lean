module
public import TriAPX.CopyTime

/-! Invert the concatenated numbering by summing each coordinate at
the unique matching position. Empty blocks contribute no candidate. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Finset Patch

namespace CopyTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, CopyIndex (n u)} (h : CopyTime k x B)
include h

theorem loc (i : ∀ u, Fin (n u)) (c : ∀ u, Fin ((B u).copies (i u)))
    (j : ∀ u, Fin ((B u).width (i u))) (a : Count k x (fun u => (i u).val))
    (b : Count k x (fun u => (c u).val)) (d : Count k x (fun u => (j u).val)) :
    Count k x (fun u => ((B u).loc (i u) (c u) (j u)).val) :=
  h.number (fun u => ⟨i u,c u,j u⟩) a b d

variable (r : ∀ u, Fin (B u).size) (a : Count k x (fun u => (r u).val))
include a

theorem extract (g : ℕ → ℕ → ℕ → ℕ)
    (t : ∀ {W : Type} {k : W → R} {z : W → Tape} {i c j : W → ℕ},
      Count k z i → Count k z c → Count k z j → Count k z (fun w => g (i w) (c w) (j w))) :
    Count k x (fun u => let d := (B u).number.symm (r u)
      g d.1.val d.2.1.val d.2.2.val) := by
  have e := h.sum (fun u d => if ((B u).number d).val = (r u).val
    then g d.1.val d.2.1.val d.2.2.val else 0)
    (fun _ _ _ d src i c j => (Check.eq ((h.pull src).number d i c j)
      (Pins.count_from a src)).select (t i c j) (.const _ _ 0))
  apply e.congr
  intro u
  rw [sum_eq_single ((B u).number.symm (r u))]
  · simp
  · intro d _ ne
    exact ite_eq_right (fun eq => ne ((B u).number.injective ((Fin.ext eq).trans ((B u).number.apply_symm_apply (r u)).symm)))
  simp

theorem level : Count k x (fun u => ((B u).level (r u)).val) :=
  h.extract r a (fun i _ _ => i) (fun b _ _ => b)

theorem copy : Count k x (fun u => ((B u).number.symm (r u)).2.1.val) :=
  h.extract r a (fun _ c _ => c) (fun _ b _ => b)

theorem localIndex : Count k x (fun u => ((B u).number.symm (r u)).2.2.val) :=
  h.extract r a (fun _ _ i => i) (fun _ _ b => b)

end CopyTime

namespace BatchTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, Batch (n u)} (h : BatchTime k x B)
include h
variable (G : GapParameters)

theorem rowIndex : CopyTime k x (fun u => (G.pack (B u)).rows) :=
  ⟨h.levels,h.copies G,h.rows⟩

theorem varIndex : CopyTime k x (fun u => (G.pack (B u)).vars) :=
  ⟨h.levels,h.copies G,h.vars⟩

end BatchTime
end TriAPX.Program
