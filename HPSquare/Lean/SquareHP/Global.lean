module

public import SquareHP.Aligned

/-! Global conclusion of the column recovery argument in the low-loss case. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

theorem global_columns (low : 672*(s.ceiling-f.score) < s.mobile) :
    955*s.anchor < (B.good f).card ∧
    B.Aligned f (B.good f) (B.post f) 0 20 ∧
    (∀ i ∈ B.good f, ∃ d ∈ dirs, ∀ t, t ≤ 20 →
      f.pos (B.post f i t).val = f.pos (B.post f i 0).val + t • d) ∧
    (∀ t, t ≤ 20 → s.width t - (B.good f).card < 46*s.anchor) := by
  refine ⟨B.many_good f low,B.aligned f,fun i hi => ?_,fun t _ => ?_⟩
  · exact (B.pick f i).column ((B.good_iff f i).mp hi)
  · have := B.many_good f low
    have := (s.bounds t).2
    have := s.lower
    unfold largest guards anchor at *
    omega

theorem guard_brackets (low : 672*(s.ceiling-f.score) < s.mobile) :
    ∃ i ∈ B.good f, ∃ j ∈ B.good f, ∀ t, t ≤ 20 →
      B.loc (B.post f i t) < s.guards/2 ∧
      s.width t - s.guards/2 ≤ B.loc (B.post f j t) ∧
      B.loc (B.post f i t) < B.loc (B.post f j t) ∧
      ∀ k ∈ B.good f, B.loc (B.post f i t) ≤ B.loc (B.post f k t) ∧
        B.loc (B.post f k t) ≤ B.loc (B.post f j t) := by
  obtain ⟨i,u,j,w,h⟩ := (B.aligned f).extremes (B.some_good f low)
  refine ⟨i,u,j,w,fun t ht => ?_⟩
  obtain ⟨range,a,b⟩ := h t (Nat.zero_le t) ht
  have := B.many_good f low
  have := (s.bounds t).2
  have := s.lower
  refine ⟨?_,?_,?_,range⟩ <;> unfold largest guards anchor at * <;> omega

theorem turns (low : 672*(s.ceiling-f.score) < s.mobile)
    {i j k l : HPos B.schedule.tape.word} (a : f.graph.Adj i j) (b : f.graph.Adj k l)
    (u : B.lineNo i + 1 = B.lineNo j) (v : B.lineNo j = B.lineNo k)
    (w : B.lineNo k + 1 = B.lineNo l) :
    (!f.page i.val j.val) = f.page k.val l.val := by
  obtain ⟨q,h⟩ := B.some_good f low
  have ok : (B.pick f q).Straight := (B.good_iff f q).mp h
  have h' := B.line_range l
  rw [(B.pick f q).prescribed ok a (by omega),(B.pick f q).prescribed ok b (by omega),← v,← u]
  exact (B.pick f q).site_switch ok (B.lineNo i) (by omega)

theorem straight_through (low : 672*(s.ceiling-f.score) < s.mobile)
    {i j k : HPos B.schedule.tape.word} (a : f.graph.Adj i j) (b : f.graph.Adj j k)
    (u : B.lineNo i + 1 = B.lineNo j) (v : B.lineNo j + 1 = B.lineNo k) :
    f.pos k.val - f.pos j.val = f.pos j.val - f.pos i.val := by
  have sw := B.turns f low a b u rfl v
  rw [f.page_swap B.tailed i.property a] at sw
  have h : f.onLeft j.val k.val ↔ ¬ f.onLeft j.val i.val := by
    simpa [Fold.page] using congrArg (fun b : Bool => b = true) sw.symm
  have ne : k.val ≠ i.val := by
    intro eq
    have := congrArg B.lineNo (show k = i from Subtype.ext eq)
    omega
  have step := (f.sides (B.schedule.tape.capped j.val j.property)
    (show k.val ∈ f.mates j.val from b) (show i.val ∈ f.mates j.val from a.symm) ne).mp h
  rwa [neg_sub] at step

end SquareHP.Rails.Size.Program
