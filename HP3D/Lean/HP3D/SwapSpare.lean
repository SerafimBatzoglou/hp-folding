module

public import HP3D.BonusPrice

/-! A paired long with no denial at the second position has either the following slot or a transverse spare. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

theorem loan_next {w : Line} (g : w.job i = .two .skip) (b : ¬w.deniedAt (i+1))
    (m : w.mode (i+1) = stay) : w.spare (i+1) ∧ w.loan (i+1) = (i:ℤ)+2 := by
  have z := Line.pair_iff.mpr (.inl g)
  have l := Line.used_lt z
  rw [Line.used,Bool.and_eq_true] at z
  obtain ⟨r,a,_⟩ := Line.denied_info z.1
  have u : i < w.a.length := by omega
  have d : 2 ≤ w.a[i+1] := by
    rcases w.plan.progress i u (by simp [g]) with ⟨_,e,_⟩|⟨_,e,_,p,_⟩
    · rw [g] at e; contradiction
    cases e.symm.trans g
    exact p.2
  obtain ⟨k,q⟩ := Line.extra_loan r b d m
  refine ⟨⟨m,k,q⟩,?_⟩
  rcases w.alloc.near (i+1) k q with e|e
  · have y : i < (requests w.a w.m).length := by simpa
    have v := w.alloc.available (i+1) k q i y (by omega)
    rw [requests_get] at v
    split at v <;> omega
  omega

variable (h : r+s.len ≤ a.length)

theorem follows (hk : k ≤ s.last) (g : (Endcap.row h k).job i = .two .skip)
    (b : ¬(Endcap.row h k).deniedAt (i+1))
    (n : ¬s.lookup firstD a r k ((s.frame k).port (i+1:ℕ))) :
    (Endcap.row h k).mode (i+1) ≠ lifted ∧
    ∀ t, t ≠ center → claim h k i (pathAt s k i + extra h k i,t) := by
  have d : ¬((Endcap.row h k).mode (i+1) = over ∨ (Endcap.row h k).mode (i+1) = lifted) := by
    unfold Endcap.row
    rw [Line.Switch.move_eq]
    split
    · simp
    rw [at_row h _ hk]
    simp only [indexed,choose]
    split
    · exact fun m => n (Endcap.selective h _ _ m).2
    simp
  refine ⟨fun m => d (.inr m),?_⟩
  intro t v
  have z := Line.pair_iff.mpr (.inl g)
  have l := Line.used_lt z
  rw [exterior h v]
  refine ⟨i+1,by simp [Line.owner,z],?_⟩
  by_cases m : (Endcap.row h k).mode (i+1) = stay
  · obtain ⟨u,e⟩ := loan_next g b m
    have w := Line.Wants.loaned (p:=pathAt s k) l v u
    rw [path_linear s k i,e,add_assoc,
      show ((1,0):Pos)+((i:ℤ)+2-↑(i+1:ℕ),0) = (2,0) by simp [Prod.mk_add_mk]] at w
    rwa [extra,remote,ite_eq_right (not_not.mpr m)]
  have u : (Endcap.row h k).abroad (i+1) 0 t :=
    ⟨m,.inl ⟨rfl,.inl (fun y => d (.inl y))⟩⟩
  have w := Line.Wants.guest (p:=pathAt s k) l v u
  rw [path_linear s k i,add_assoc] at w
  rw [extra,remote,ite_eq_left m]; exact w

end Swap
end
end HP3D.Lower.Patch
