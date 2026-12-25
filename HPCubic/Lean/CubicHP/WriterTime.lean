module

public import CubicHP.LastWriter

/-! A unary last-writer register suffices. The nested scan for the
incoming state is independent of that register. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Suffix Arm LocalPlan
noncomputable section
open scoped Classical

variable {U : Type} {x : U → Bits} {p : U → ℕ → Prop} {t : U → ℕ → ℕ}
  {n u r : U → ℕ}

theorem Query.incoming (q : Query x p) (a : Access x t) (j : Num x n) :
    Num x (fun v => LocalPlan.incoming (p v) (t v) (n v)) := by
  let y := fun v => price (p v)
  have o : Offer x (fun v => Mixed.Policy.menu (policy (p v) (t v))) :=
    q.choose y (q := fun v => decidePiece (p v) (t v) (y v)) (q.small a y)
  exact o.state q (q.prev j)

theorem Query.startAt (q : Query x p) (a : Access x t) (j : Num x n) :
    Num x (fun v => LocalPlan.startAt (p v) (t v) (n v)) := by
  have b := q.incoming a j
  exact (b.div (Num.lit _ 2)).sub (((Num.lit _ 228).cmp (q.pieceSize j)).cond
    (Num.lit _ 0) (Num.reserve (q.prev j) j b))

theorem Query.writer (q : Query x p) (a : Access x t) (h : Num x n) (k : Num x r) :
    Num x (fun v => LocalPlan.writer (p v) (t v) (n v) (r v)) := by
  let val := fun v => visit (p v) (updateRank (p v) (t v) (r v)) 0 (n v)
  let tape := fun v j => unary (val v j)
  apply Fast.fold (a := tape) h
  · exact (Num.lit _ 0).congr fun v => by simp [val,visit]
  · exact h.bound.range fun v j e => (writer_bound _ _ _ _ _).trans e
  · have src := Advance.source (fun _ => ()) x n tape
    have idx := Advance.index (fun _ => ()) x n tape
    have cur : Num _ (fun v : Visit n => val v.1 v.2.val) :=
      Advance.state (fun _ => ()) x n tape
    have qq : Query (fun v : Visit n => argument x tape v.1 v.2.val) (fun v : Visit n => p v.1) := q.via Sigma.fst src
    have aa : Access (fun v : Visit n => argument x tape v.1 v.2.val) (fun v : Visit n => t v.1) := a.via Sigma.fst src
    have ok := qq.survives idx.succ (h.via Sigma.fst src)
    have write := (qq.startAt (t := fun v : Visit n => t v.1) aa idx.succ).cmp (k.via Sigma.fst src)
    apply Count.congr (ok.cond (write.cond idx.succ cur) cur)
    intro v
    exact (visit.eq_2 _ _ _ _ _).symm

theorem Reads.indexed {A B : Type} [Fintype A] {keyOf : U → A}
    (a : Reads x keyOf) (j : Num x r) (f : A → List B) (d : B) (g : B → ℕ) :
    Num x (fun v => g ((f (keyOf v))[r v]?.getD d)) := by
  let b := Finset.univ.sup (fun i => (f i).length)
  apply ((a.pair (j.capped b)).number (fun z => g ((f z.1)[z.2.val]?.getD d))).congr
  intro v
  have h : (f (keyOf v)).length ≤ b :=
    Finset.le_sup (f := fun i => (f i).length) (Finset.mem_univ _)
  simp only [cap]
  rcases le_total (r v) b with e|e
  · rw [min_eq_right e]
  rw [min_eq_left e,List.getElem?_eq_none h,List.getElem?_eq_none (h.trans e)]

theorem uniform_last {A : Type} (a b d : A) (c j : ℕ) :
    (List.replicate c a ++ [b])[j]?.getD d =
      if j < c then a else if j = c then b else d := by
  split
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [*]
  split
  · subst j
    simp
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl

theorem Query.fragment (q : Query x p) (a : Access x t) (j : Num x n)
    (b : Num x u) (k : Num x r) :
    Num x (fun v => (Arm.read (LocalPlan.fragment (p v) (t v) (n v) (u v)) (r v)).code) := by
  have len := q.pieceSize j
  have mass := q.targets (j.sub len) j
  have c := Num.before (b.div (Num.lit _ 2))
  have h := (mass.sub c).sub (Num.lit _ 2)
  have big := (k.eq (c.sub (Num.lit _ 1))).cond
    (((Num.lit _ 5).mul h).add (Num.lit _ 3)) (Num.lit _ 0)
  have small := (q.key a j b).indexed k
    (fun z => tags z.1 0 (select z)) (.quiet false) Tag.code
  apply (((Num.lit _ 228).cmp len).cond big small).congr
  intro v
  simp only [LocalPlan.fragment,Arm.read,longTags]
  split
  · rw [uniform_last]
    split_ifs <;> first | rfl | omega
  · rfl

theorem Query.spans (q : Query x p) (a : Access x t) (j : Num x n)
    (b : Num x u) (k : Num x r) :
    Num x (fun v => widthAt (LocalPlan.spans (p v) (t v) (n v) (u v)) (r v)) := by
  have len := q.pieceSize j
  have c := Num.before (b.div (Num.lit _ 2))
  have d := c.sub (Num.lit _ 1)
  have big := (k.lt d).cond (Num.lit _ 1) ((k.eq d).cond (len.sub d) (Num.lit _ 0))
  have small := (q.key a j b).indexed k (fun z => widths (select z)) 0 id
  apply (((Num.lit _ 228).cmp len).cond big small).congr
  intro v
  simp only [LocalPlan.spans,widthAt]
  split
  · rw [uniform_last]
  · rfl

end
end CubicHP.Ratio.Cost
