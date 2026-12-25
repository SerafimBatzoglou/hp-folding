module

public import SquareHP.Span

/-! Compare contacts by their H indices in A order and reverse B order.
    Different arms of a single block inherit the physical row comparison. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {i j k l : HPos B.schedule.tape.word}

noncomputable def coord (i : HPos B.schedule.tape.word) :=
  if (B.arm i).val < 11 then i.val.val else B.schedule.tape.word.length - i.val.val

noncomputable def lineNo (i : HPos B.schedule.tape.word) := row (B.arm i).val

theorem arm_lt (h : (B.arm i).val < (B.arm k).val) : i.val.val < k.val.val := by
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  obtain ⟨q,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 k
  rw [arm,arm,B.arm_site,B.arm_site] at h
  exact B.schedule.tape.rank_lt.mpr (Mark.arm_order h)

theorem compare_arm (same : (B.arm i).val < 11 ↔ (B.arm k).val < 11)
    (ne : B.arm i ≠ B.arm k) :
    B.coord i < B.coord k ↔ B.lineNo i < B.lineNo k := by
  have a := i.val.isLt
  have b := k.val.isLt
  have c := (B.arm i).isLt
  have d := (B.arm k).isLt
  unfold coord lineNo row
  rcases lt_or_gt_of_ne (mt Fin.ext ne) with h|h
  · have := B.arm_lt h
    split_ifs <;> omega
  · have := B.arm_lt h
    split_ifs <;> omega

theorem coord_inj (same : (B.arm i).val < 11 ↔ (B.arm k).val < 11)
    (eq : B.coord i = B.coord k) : i = k := by
  have a := i.val.isLt
  have b := k.val.isLt
  apply Subtype.ext
  apply Fin.ext
  unfold coord at eq
  split_ifs at eq <;> omega

theorem page_forward (u : f.graph.Adj i j) (v : f.graph.Adj k l)
    (same : f.page i.val j.val = f.page k.val l.val)
    (ak : (B.arm k).val < 11) (bj : 11 ≤ (B.arm j).val)
    (ik : i.val.val < k.val.val) (jl : j ≠ l) : l.val.val < j.val.val := by
  have eq : f.onLeft i.val j.val ↔ f.onLeft k.val l.val := by
    simpa only [Fold.page, decide_eq_decide] using same
  exact f.page_order B.schedule.tape.capped B.tailed i.property k.property u v eq ik
    (B.arm_lt (ak.trans_le bj)) (fun h => jl (Subtype.ext h))

theorem page_first (u : f.graph.Adj i j) (v : f.graph.Adj k l)
    (same : f.page i.val j.val = f.page k.val l.val)
    (ai : (B.arm i).val < 11) (ak : (B.arm k).val < 11)
    (ik : i ≠ k) (jl : j ≠ l) :
    B.coord i < B.coord k ↔ B.coord j < B.coord l := by
  have bj := (B.opposite_adj f _ _ u).mp ai
  have bl := (B.opposite_adj f _ _ v).mp ak
  rw [coord,coord,coord,coord,ite_eq_left ai,ite_eq_left ak,
    ite_eq_right (not_lt.mpr bj),ite_eq_right (not_lt.mpr bl)]
  have a := j.val.isLt
  have b := l.val.isLt
  have ne : i.val.val ≠ k.val.val := fun e => ik (Subtype.ext (Fin.ext e))
  rcases lt_or_gt_of_ne ne with h|h
  · have := B.page_forward f u v same ak bj h jl
    omega
  · have := B.page_forward f v u same.symm ai bl h jl.symm
    omega

theorem page_compare (u : f.graph.Adj i j) (v : f.graph.Adj k l)
    (same : f.page i.val j.val = f.page k.val l.val)
    (colors : (B.arm i).val < 11 ↔ (B.arm k).val < 11)
    (ik : i ≠ k) (jl : j ≠ l) :
    B.coord i < B.coord k ↔ B.coord j < B.coord l := by
  by_cases hi : (B.arm i).val < 11
  · exact B.page_first f u v same hi (colors.mp hi) ik jl
  have a := B.opposite_adj f _ _ u
  have b := B.opposite_adj f _ _ v
  unfold opposite at a b
  rw [f.page_swap B.tailed i.property u, f.page_swap B.tailed k.property v] at same
  exact (B.page_first f u.symm v.symm same (by omega) (by omega) jl ik).symm

theorem page_rows (u : f.graph.Adj i j) (v : f.graph.Adj k l)
    (same : f.page i.val j.val = f.page k.val l.val)
    (colors : (B.arm i).val < 11 ↔ (B.arm k).val < 11)
    (ik : B.arm i ≠ B.arm k) (jl : B.arm j ≠ B.arm l) :
    B.lineNo i < B.lineNo k ↔ B.lineNo j < B.lineNo l := by
  have a := B.opposite_adj f _ _ u
  have b := B.opposite_adj f _ _ v
  unfold opposite at a b
  rw [← B.compare_arm colors ik,← B.compare_arm (by omega) jl]
  exact B.page_compare f u v same colors (fun e => ik (congrArg B.arm e))
    (fun e => jl (congrArg B.arm e))

end SquareHP.Rails.Size.Program
