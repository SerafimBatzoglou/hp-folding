module

public import SquareHP.TokenLanes

/-! Real H endpoints, in the orientation of increasing rank. The same
    elapsed length rule applies to a forward arm and a backward arm. -/
@[expose] public section
namespace SquareHP.Rails.Size
namespace Program
variable {s : Size} (B : s.Program)

def Window (l a b : ℕ) (n : ℤ) : Prop :=
  ∃ x y : HPos B.schedule.tape.word,
    B.lineNo x = l ∧ B.lineNo y = l ∧ B.loc x = a ∧ B.loc y = b ∧
    (B.coord y:ℤ) = B.coord x + n

theorem time_window {l a b : ℕ} (r : l ≤ 20) (le : a ≤ b) (h : b < s.width l) :
    B.Window l a b ((∑ x ∈ Finset.Ico a b, B.intra l x:ℕ):ℤ) := by
  obtain ⟨t,rfl⟩ := row_exists r
  let p : Mark s := ⟨t,⟨a,le.trans_lt h⟩⟩
  let q : Mark s := ⟨t,⟨b,h⟩⟩
  refine ⟨p.site B.schedule.tape,q.site B.schedule.tape,?_,?_,B.loc_site p,B.loc_site q,?_⟩
  · rw [lineNo,arm,B.arm_site]
  · rw [lineNo,arm,B.arm_site]
  have e := B.schedule.interval t.isLt (show a+(b-a) < s.width (row t.val) by omega)
  dsimp only at e
  rw [Nat.add_sub_of_le le] at e
  have x := (p.site B.schedule.tape).val.isLt
  have y := (q.site B.schedule.tape).val.isLt
  rw [B.schedule.read_time] at x y
  rw [coord,coord,arm,arm,B.arm_site,B.arm_site,B.schedule.read_time,B.schedule.read_time,
    Finset.sum_Ico_eq_sum_range]
  dsimp only [p,q] at x y ⊢
  change (if t.val < 11 then _ = _ + ∑ i ∈ Finset.range (b-a), B.intra (row t.val) (a+i)
    else _ = _ + ∑ i ∈ Finset.range (b-a), B.intra (row t.val) (a+i)) at e
  split at e <;> rename_i u
  · rw [ite_eq_left u,ite_eq_left u]
    omega
  rw [ite_eq_right u,ite_eq_right u]
  omega

end Program

namespace Plan
variable (P : Plan) {r j : ℕ}

def leadRank (j : ℕ) := P.place 10 (29+33*j)

theorem window_width (j : ℕ) : P.endRank 10 (j+4) = P.leadRank j+438 := by
  exact P.span_width j 4

theorem paid_window (hr : r ≤ 4) (valid : j+4 < P.size.groups) :
    P.program.Window (10+r) (P.leadRank j) (P.endRank 10 (j+4))
      ((P.movement 10 j true:ℤ)+P.laneLength r j 4) := by
  have le := P.window_width j
  have len := (P.limits mobileBlock (j := j+4) valid).2.2
  have n : P.endRank 10 (j+4) < P.size.width (10+r) := by
    rw [mobileBlock.width P.size _ (by omega) (by omega)]
    omega
  have b := P.program.time_window (by omega : 10+r ≤ 20)
    (by omega : P.leadRank j ≤ P.endRank 10 (j+4)) n
  have f : P.program.intra (10+r) (P.leadRank j) = P.movement 10 j true := by
    rw [P.read mobileBlock hr]
    exact (P.list_move 10 r (j := j) (show j ≤ P.size.groups by omega)).2
  rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ (P.leadRank j)) (by omega),
    Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add,f,Nat.cast_add] at b
  exact b

end Plan
end SquareHP.Rails.Size

namespace SquareHP.Rails.Instance
variable (A : Instance)

theorem replacement {i r : ℕ} (h : i ∈ A.stock.T) (hr : r ≤ 4) (k : ℕ) :
    A.plan.program.Window (10+r) (A.plan.leadRank (A.start i)) (A.plan.endRank 10 (A.start i+4))
      (A.payment i k r + A.drawCost i k r) := by
  rw [A.pays h hr]
  exact A.plan.paid_window hr (A.token_valid h)

end SquareHP.Rails.Instance
