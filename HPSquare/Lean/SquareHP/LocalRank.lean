module

public import SquareHP.Adjacent

/-! Read an arbitrary H site as its physical row and its zero-based local
    rank in that row. Both are input labels, independent of the geometry. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) {i j : HPos B.schedule.tape.word}

noncomputable def decode (i : HPos B.schedule.tape.word) : Mark s :=
  ((Mark.site_bijective B.schedule.tape).2 i).choose

theorem decode_site (p : Mark s) : B.decode (p.site B.schedule.tape) = p :=
  (Mark.site_bijective B.schedule.tape).1
    ((Mark.site_bijective B.schedule.tape).2 _).choose_spec

noncomputable def loc (i : HPos B.schedule.tape.word) := (B.decode i).loc.val

theorem loc_site (p : Mark s) : B.loc (p.site B.schedule.tape) = p.loc.val := by
  exact congrArg (fun q : Mark s => q.loc.val) (B.decode_site p)

theorem loc_bound (i : HPos B.schedule.tape.word) : B.loc i < s.width (B.lineNo i) := by
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  rw [B.loc_site,lineNo,arm,B.arm_site]
  exact p.loc.isLt

theorem time_of (i : HPos B.schedule.tape.word) :
    i.val.val = B.schedule.time (B.arm i).val (B.loc i) := by
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  rw [B.loc_site,arm,B.arm_site,B.schedule.read_time]

theorem loc_inj (r : B.lineNo i = B.lineNo j) (e : B.loc i = B.loc j) : i = j := by
  apply Subtype.ext
  apply Fin.ext
  rw [B.time_of i,B.time_of j,B.line_eq.mp r,e]

theorem compare_loc (r : B.lineNo i = B.lineNo j) :
    B.coord i < B.coord j ↔ B.loc i < B.loc j := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  obtain ⟨⟨b,y⟩,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 j
  rw [B.line_eq,arm,arm,B.arm_site,B.arm_site] at r
  change a = b at r
  subst b
  let p : Mark s := ⟨a,x⟩
  let q : Mark s := ⟨a,y⟩
  have c : (p.site B.schedule.tape).val.val < (q.site B.schedule.tape).val.val ↔
      if a.val < 11 then x < y else y < x :=
    B.schedule.tape.rank_lt.trans (Mark.serial_order a x y)
  have d : (q.site B.schedule.tape).val.val < (p.site B.schedule.tape).val.val ↔
      if a.val < 11 then y < x else x < y :=
    B.schedule.tape.rank_lt.trans (Mark.serial_order a y x)
  rw [coord,coord,arm,arm,B.arm_site,B.arm_site,B.loc_site,B.loc_site]
  change (if a.val < 11 then _ else _) < (if a.val < 11 then _ else _) ↔ x.val < y.val
  split
  next h => exact (c.trans (by rw [ite_eq_left h]; rfl))
  next h =>
    rw [ite_eq_right h] at d
    have u := (p.site B.schedule.tape).val.isLt
    have v := (q.site B.schedule.tape).val.isLt
    change B.schedule.tape.word.length - (p.site B.schedule.tape).val.val <
      B.schedule.tape.word.length - (q.site B.schedule.tape).val.val ↔ x.val < y.val
    omega

theorem rank_order (f : Fold B.schedule.tape.word) {k l : HPos B.schedule.tape.word}
    (a : f.graph.Adj i j) (b : f.graph.Adj k l)
    (x : B.lineNo i = B.lineNo k) (y : B.lineNo j = B.lineNo l)
    (ik : i ≠ k) (jl : j ≠ l) :
    B.loc i < B.loc k ↔ B.loc j < B.loc l := by
  rw [← B.compare_loc x,← B.compare_loc y]
  exact B.same_order f a b x y ik jl

end SquareHP.Rails.Size.Program
