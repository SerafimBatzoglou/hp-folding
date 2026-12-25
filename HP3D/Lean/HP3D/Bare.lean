module

public import HP3D.ReleaseRule

/-! A repair with a long partner leaves its middle station
unclaimed by every job, including jobs on the other rows. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier Job

namespace Line
variable {w : Line} {i j : ℕ} {t : Token} {p : Path}

theorem pair_iff : w.used (i+1) = true ↔
    w.job i = .two .skip ∨ w.job i = .two .save := by
  rw [used,Bool.and_eq_true,Bool.not_eq_true']
  by_cases e : w.deniedAt i
  · obtain ⟨l,_,_⟩ := denied_info e
    have d : i ≠ w.n := by unfold n; omega
    cases g : w.used i <;> simp [job,g,d,e,double]; tauto
  simp [job,e]; split_ifs <;> simp

theorem no_next (h : w.job i = .two .skip) : w.job (i+1) = .off := by
  simp [job,show w.used (i+1) = true from pair_iff.mpr (.inl h)]

theorem only_center (g : t ∈ (w.job i).stock) (d : t.2 = center) :
    t.1 = (-1,0) ∨ t.1 = 0 ∧ w.job i = .two .save := by
  cases e : w.job i with
  | off => rw [e] at g; contradiction
  | stop => rw [e] at g; simp [stock] at g; simp [g]
  | two j =>
    have b : j = .skip ∨ j = .save := by
      unfold job at e
      split_ifs at e
      unfold double at e; split at e <;> simp_all
    rw [e] at g
    rcases b with rfl|rfl <;> simp [stock,Duo.uses,full] at g <;>
      rcases g with (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp_all
  | one j =>
    have b : j ≠ .vacant ∧ j ≠ .replace := by
      unfold job at e
      split_ifs at e
      obtain rfl := Job.one.inj e
      unfold single
      split_ifs <;> try decide
      unfold extra
      cases w.mode i <;> simp; split <;> simp
    rw [e] at g
    cases j <;> simp [stock,Solo.uses,full] at g b <;> grind

theorem bare (v : linear p) (h : w.job i = .two .skip) :
    ¬(w.job j).has (p j) (p i,center) := by
  rintro ⟨t,g,d⟩
  have e : p j+t.1 = p i := congrArg Prod.fst d
  rw [linear_at v j,linear_at v i,add_assoc] at e
  have a := congrArg Prod.fst (add_left_cancel e)
  rcases only_center g (show t.2 = center from congrArg Prod.snd d) with x|⟨x,u⟩
  · simp only [Prod.fst_add,x] at a
    rw [show j = i+1 by omega,no_next h] at g; contradiction
  simp only [x,add_zero] at a
  rw [show j = i by omega,h] at u; contradiction

end Line

namespace Board
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Board s a r}

theorem bare (h : (b.rows k).job i = .two .skip) (e : color k = color l) :
    ¬((b.rows l).job j).has (pathAt s l j) (pathAt s k i,center) := by
  rintro ⟨t,g,d⟩
  have z : axis (color l) (level l) + t.1.2 = axis (color k) (level k) :=
    congrArg (fun u : Token => u.1.2) d
  rcases Line.only_center g (show t.2 = center from congrArg Prod.snd d) with x|⟨x,_⟩ <;>
    simp only [x,Prod.snd_zero,add_zero] at z <;>
    obtain rfl := parallel_rows e z.symm <;>
    exact Line.bare (path_linear s k) h (j:=j) ⟨t,g,d⟩

end Board
end
end HP3D.Lower.Patch
