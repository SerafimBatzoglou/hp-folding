module

public import CubicHP.WriterTime

/-! Recover tags, widths and prefix sums, on all ranks of either arm. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Arm LocalPlan Suffix
noncomputable section

variable {U V : Type} {x : U → Bits} {y : V → Bits} {p : U → ℕ → Prop}
  {t : U → ℕ → ℕ} {n r : U → ℕ} {xs : U → Tags} {ds : U → List ℕ} {a : U → Tag}

structure TagTime (x : U → Bits) (a : U → Tag) : Prop where
  code : Num x (fun v => (a v).code)

structure TagsTime (x : U → Bits) (xs : U → Tags) : Prop where
  len : Num x (fun v => (xs v).length)
  atIndex : Access x (fun v i => (Arm.read (xs v) i).code)

theorem TagsTime.via (q : TagsTime x xs) (g : V → U) (src : Writes y (fun v => x (g v))) :
    TagsTime y (fun v => xs (g v)) := ⟨q.len.via g src,Access.via (s := fun v i => (Arm.read (xs v) i).code) q.atIndex g src⟩

theorem TagsTime.read (q : TagsTime x xs) (k : Num x r) :
    TagTime x (fun v => Arm.read (xs v) (r v)) :=
  ⟨q.atIndex id (Writes.input _) k⟩

theorem TagTime.active (q : TagTime x a) : Test x (fun v => (a v).active) := by
  apply ((Num.lit _ 2).cmp q.code).iff
  intro v
  cases a v <;> simp [Tag.active,Tag.code] <;> split_ifs <;> omega

theorem TagTime.two (q : TagTime x a) : Test x (fun v => (a v).two) := by
  apply ((Num.lit _ 3).cmp (q.code.mod (Num.lit _ 5))).iff
  intro v
  cases a v <;> simp [Tag.two,Tag.code] <;> split_ifs <;> omega

theorem TagTime.spare (q : TagTime x a) : Test x (fun v => (a v).spare) := by
  apply ((q.code.mod (Num.lit _ 5)).eq (Num.lit _ 4)).iff
  intro v
  cases a v with
  | quiet b => cases b <;> decide
  | single c => simp [Tag.spare,Tag.code]
  | double h b => cases b <;> simp [Tag.spare,Tag.code]

theorem TagTime.guard (q : TagTime x a) : Test x (fun v => (a v).guard) := by
  apply (q.two.and ((Num.lit _ 18).cmp (q.code.div (Num.lit _ 5)))).iff
  intro v
  cases a v <;> simp [Tag.two,Tag.guard,Tag.code]
  split_ifs <;> omega

theorem TagTime.credit (q : TagTime x a) : Num x (fun v => (a v).credit) := by
  have z := q.code.div (Num.lit _ 5)
  apply (q.active.cond (q.two.cond ((Num.lit _ 3).mul z) z) q.code).congr
  intro v
  cases a v <;> simp [Tag.active,Tag.two,Tag.credit,Tag.code] <;> first | omega | split <;> omega

theorem TagTime.need (q : TagTime x a) : Num x (fun v => (a v).need) := by
  apply (q.two.cond ((q.code.div (Num.lit _ 5)).add (Num.lit _ 4))
    (Num.div q.credit.succ (Num.lit _ 2))).congr
  intro v
  cases a v <;> simp [Tag.need,Tag.two,Tag.code]
  split_ifs <;> omega

theorem Query.replay (q : Query x p) (a : Access x t) (j : Num x n) (k : Num x r)
    (ok : ∀ v, Balanced (p v) (n v)) :
    TagTime x (fun v => Arm.read (reconstruct (p v) (t v) (n v)) (r v)) ∧
    Num x (fun v => widthAt (spanList (p v) (t v) (n v)) (r v)) := by
  have m := q.writer a j k
  have b := q.incoming a m
  have i := k.sub (q.startAt a m)
  have z := m.eq (Num.lit _ 0)
  constructor
  · constructor
    apply (z.cond (Num.lit _ 0) (q.fragment a m b i)).congr
    intro v
    have eq := congrArg Prod.fst (writer_correct (ok v) le_rfl (t v) (r v))
    rw [fetch] at eq
    split at eq <;> rename_i h
    · rw [ite_eq_left h]; exact eq.symm
    · rw [ite_eq_right h]; exact eq.symm
  · apply (z.cond (Num.lit _ 0) (q.spans a m b i)).congr
    intro v
    have eq := congrArg Prod.snd (writer_correct (ok v) le_rfl (t v) (r v))
    rw [fetch] at eq
    split at eq <;> rename_i h
    · rw [ite_eq_left h]; exact eq.symm
    · rw [ite_eq_right h]; exact eq.symm

structure RawTime (x : U → Bits) (xs : U → Tags) (ds : U → List ℕ) : Prop where
  tags : TagsTime x xs
  widths : Access x (fun v => widthAt (ds v))

theorem RawTime.via (q : RawTime x xs ds) (g : V → U) (src : Writes y (fun v => x (g v))) :
    RawTime y (fun v => xs (g v)) (fun v => ds (g v)) :=
  ⟨q.tags.via g src,Access.via (s := fun v => widthAt (ds v)) q.widths g src⟩

theorem Query.raw (q : Query x p) (a : Access x t) (j : Num x n)
    (ok : ∀ v, Balanced (p v) (n v)) :
    RawTime x (fun v => reconstruct (p v) (t v) (n v))
      (fun v => spanList (p v) (t v) (n v)) := by
  have o : Offer x (fun v => Mixed.Policy.menu (policy (p v) (t v))) :=
    q.choose (fun v => price (p v))
      (q := fun v => decidePiece (p v) (t v) (price (p v)))
      (q.small a (fun v => price (p v)))
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply ((o.state q j).div (Num.lit _ 2)).congr
    exact fun v => (scan_yield (ok v) le_rfl (t v)).1.size.symm
  · intro W g w i src k
    exact (Query.replay (p := fun v => p (g v)) (t := fun v => t (g v))
      (q.via g src) (a.via g src) (j.via g src) k (fun v => ok (g v))).1.code
  · intro W g w i src k
    exact (Query.replay (p := fun v => p (g v)) (t := fun v => t (g v))
      (q.via g src) (a.via g src) (j.via g src) k (fun v => ok (g v))).2

theorem width_sum (ds : List ℕ) (r : ℕ) :
    ∑ j ∈ Finset.range r, widthAt ds j = ordinal ds r := by
  induction r generalizing ds with
  | zero => simp [ordinal]
  | succ r ih =>
    rw [Finset.sum_range_succ']
    cases ds with
    | nil => simp [widthAt,ordinal]
    | cons d ds =>
      simp only [widthAt,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      change (∑ j ∈ Finset.range r, widthAt ds j) + d = _
      rw [ih]
      simp [ordinal,Nat.add_comm]

theorem RawTime.ordinal (q : RawTime x xs ds) (k : Num x r) :
    Num x (fun v => LocalPlan.ordinal (ds v) (r v)) :=
  (k.sum (f := fun v => widthAt (ds v)) q.widths).congr fun _ => width_sum _ _

open Circle

theorem rawFront : RawTime letters frontTags frontWidth := by
  have a : Input letters id := Writes.input _
  apply Query.raw (p := primary) (t := forward) a.primary a.front scans.cut
  exact fun w _ h => left_prefix (h.trans (by have := (plans w).split w; omega))

theorem rawBack : RawTime letters backTags backWidth := by
  have a : Input letters id := Writes.input _
  apply Query.raw (p := opposite) (t := backward) a.opposite a.back scans.other
  exact fun w _ h => right_prefix (h.trans (by have := (plans w).split w; omega))

theorem timeGroups : Num letters groups :=
  ((rawFront.tags.len.minimum rawBack.tags.len).div (Num.lit _ 8)).sub (Num.lit _ 1)

end
end CubicHP.Ratio.Cost
