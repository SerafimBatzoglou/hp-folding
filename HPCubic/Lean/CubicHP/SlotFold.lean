module

public import CubicHP.SlotTime

/-! Polynomial summation over a whole edited row, including its real
endpoint. The summand can itself use access to the input and indices. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Cost Opt Bands CubicHP.Machine.Stack

variable {U V : Type} {x : U → Bits} {y : V → Bits} {s : U → Stream} {a : U → Action}
    {ds : U → List Opt.Move} {k i j : U → ℕ} {f : U → Slot → ℕ} {w : U → Word}

def SlotEval (x : U → Bits) (f : U → Slot → ℕ) :=
  ∀ {V : Type} (g : V → U) {y : V → Bits} {p : V → Slot},
    Writes y (fun v => x (g v)) → SlotTime y p → Num y (fun v => f (g v) (p v))

theorem SlotEval.via (q : SlotEval x f) (g : V → U) (r : Writes y (fun v => x (g v))) :
    SlotEval y (fun v => f (g v)) :=
  fun {_} h {_ _} t p => q (g ∘ h) (Writes.via r h t) p

theorem action_fold (h : ActionTime x a) (l : Num x k) (m : Num x i) (q : SlotEval x f) :
    Num x (fun u => (((a u).slots (k u) (i u)).map (f u)).sum) := by
  have extra := q id (Writes.input _) (p := fun u =>
    ⟨k u+((a u).width-1),i u,true,0⟩)
    ⟨l.add (h.width.sub (Num.lit _ 1)),m,Num.lit _ 1,Num.lit _ 0⟩
  let term := fun u j => if j ∈ (a u).rule.deleted then 0
    else f u ⟨k u+j,i u,false,(a u).credit j⟩
  have z : Num x (fun u => ∑ j ∈ Finset.range (a u).width, term u j) := by
    apply Num.sum h.width (f := term)
    intro W g b j r n
    have e := h.via g r
    have v := q g r (p := fun z => ⟨k (g z)+j z,i (g z),false,(a (g z)).credit (j z)⟩)
      ⟨(l.via g r).add n,m.via g r,Num.lit _ 0,e.credit n⟩
    exact (e.deleted n).cond (Num.lit _ 0) v
  exact (z.add (h.pad.cond extra (Num.lit _ 0))).congr fun _ => (action_sum _ _ _ _).symm

theorem plan_via (q : PlanInput x ds) (g : V → U) (r : Writes y (fun v => x (g v))) :
    PlanInput y (fun v => ds (g v)) :=
  ⟨q.len.via g r,fun {_} h {_ _} p j => q.widths (g ∘ h) (Writes.via r h p) j,
    fun {_} h {_ _} p j => q.tags (g ∘ h) (Writes.via r h p) j,
    fun {_} h {_ _} p j => q.fees (g ∘ h) (Writes.via r h p) j⟩

theorem issue_fold (b : RowInput x s) (p : PlanInput x ds) (q : SlotEval x f) :
    Num x (fun u => ((generate (issue (s u) (ds u)) 0 0).map (f u)).sum) := by
  have z := Num.lit x 0
  have endpt := q id (Writes.input _) (p := fun u =>
    ⟨0+prefixWidth (ds u) (ds u).length,0+(ds u).length,false,0⟩)
    ⟨z.add (width_time p p.len),z.add p.len,z,z⟩
  let term := fun u j => ((batch (s u) (ds u) 0 0 j).map (f u)).sum
  have rows : Num x (fun u => ∑ j ∈ Finset.range (ds u).length, term u j) := by
    apply Num.sum p.len (f := term)
    intro W g y j r m
    have a := plan_via p g r
    exact action_fold (issued_time (b.via g r) a m) ((Num.lit _ 0).add (width_time a m))
      ((Num.lit _ 0).add m) (q.via g r)
  exact (rows.add endpt).congr fun _ => (generate_sum _ _ _ _ _).symm

theorem row_fold (a : Input x w) (o : Bool) (t : Index) (q : SlotEval x f) :
    Num x (fun u => ((lists (w u) o t).map (f u)).sum) := by
  have b := row_time a o t.2.2
  exact issue_fold b (b.plan_time t.1 t.2.1) q

theorem list_length (a : Input x w) (o : Bool) (t : Index) :
    Num x (fun u => (lists (w u) o t).length) := by
  apply (row_fold a o t (f := fun _ _ => 1) (fun {_} _ {_ _} _ _ => Num.lit _ 1)).congr
  intro u
  simp [List.map_const']

end CubicHP.Ratio.Frontier.Interval.Edit
