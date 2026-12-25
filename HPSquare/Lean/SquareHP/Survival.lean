module

public import SquareHP.GroupCost

/-! A retained group has two synchronized ends and small total cost
    including both end intervals. All eight rail groups are retained. -/
@[expose] public section
namespace SquareHP.Rails

namespace Grid
variable {n k : ℕ} (G : Grid n k)

structure Kept (base g j : ℕ) : Prop where
  start : ∀ r, (G r).Holds (G.startGroup base g j) (codePos base g j 3)
  stop : ∀ r, (G r).Holds (G.endGroup base g j) (codePos base g (j+1) 0)
  cheap : 4*G.charge (G.gapRange base g j) < g

end Grid

namespace Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)

noncomputable def dropped :=
  (B.grid f low h).reject s.baseLink (s.pitch l) (s.countF l)

theorem drop_bound : (B.dropped f low h).card*s.pitch l ≤
    400*(B.loss f (l+1)+B.loss f (l+3)) := by
  have a := (B.grid f low h).reject_bound (B.code_framed f low h 1) (B.code_framed f low h 3)
  have := B.centers_size f low h
  unfold dropped
  omega

theorem rails_intact (rail : l ≠ 10) : B.dropped f low h = ∅ := by
  apply Finset.card_eq_zero.mp
  by_contra! pos
  have ge := Nat.mul_le_mul_right (s.pitch l) (show 1 ≤ (B.dropped f low h).card by omega)
  rw [one_mul] at ge
  have a := B.drop_bound f low h
  have b := B.local_loss f h
  have p : s.pitch l = s.mobile := ite_eq_right rail
  omega

theorem hold_one {j : ℕ} (a : B.Synced f low h j) (hj : j ≤ s.countF l)
    {u : ℕ} (v : u ≤ 3) (r : Fin 5) :
    (B.grid f low h r).Holds (B.codeIndex f low h 1 j u) (codePos s.baseLink (s.pitch l) j u) := by
  have e : B.codeIndex f low h 1 j u = B.codeIndex f low h 2 j u :=
    B.grid_unique f low h 1 (B.code_framed f low h 1 j hj u v) (a u v 1)
  rw [e]
  exact a u v r

theorem kept (rules : B.ListRules l) {j : ℕ} (hj : j < s.countF l)
    (ok : j ∉ B.dropped f low h) :
    (B.grid f low h).Kept s.baseLink (s.pitch l) j := by
  let G := B.grid f low h
  obtain ⟨a,b,z⟩ := G.admitted (base := s.baseLink) (g := s.pitch l) hj ok
  have first := B.recover f low h rules hj.le (G.not_bad 1 (.inl rfl) hj.le a)
    (G.not_bad 3 (.inr rfl) hj.le a)
  have last := B.recover f low h rules (j := j+1) hj (G.not_bad 1 (.inl rfl) hj b)
    (G.not_bad 3 (.inr rfl) hj b)
  exact ⟨B.hold_one f low h first hj.le (u := 3) le_rfl,
    B.hold_one f low h last hj (u := 0) (by decide),z⟩

end Size.Program

namespace Size.Plan
variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)

theorem all_rails {l : ℕ} (h : Program.Block l) (rail : l ≠ 10) (j : ℕ) (hj : j < 4) :
    (P.program.grid f low h).Kept P.size.baseLink P.size.mobile j := by
  have eq : P.size.pitch l = P.size.mobile := ite_eq_right rail
  rw [← eq]
  apply P.program.kept f low h (P.rules h)
  · rwa [countF,ite_eq_right rail]
  · rw [P.program.rails_intact f low h rail]
    exact Finset.notMem_empty j

theorem mobile_groups (h : Program.Block 10) :
    ∃ D : Finset ℕ, D.card*3 ≤ 400*(P.size.ceiling-f.score) ∧
      ∀ j, j < P.size.groups → j ∉ D →
        (P.program.grid f low h).Kept P.size.baseLink 3 j := by
  refine ⟨P.program.dropped f low h,?_,fun j hj ok => ?_⟩
  · have e := P.program.drop_bound f low h
    have p : P.size.pitch 10 = 3 := rfl
    rw [p] at e
    exact e.trans (Nat.mul_le_mul_left 400 (P.program.local_loss f h))
  · exact P.program.kept f low h (P.rules h) hj ok

end Size.Plan
end SquareHP.Rails
