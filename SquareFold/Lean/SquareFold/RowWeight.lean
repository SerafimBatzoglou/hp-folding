module

public import SquareFold.RowCheck
public import CubicHP.StackCounts

/-! Read H bits from the actual word and count the H-H edges charged
to a single transition, by two bounded table sums. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}
  {w : U → Word} {a b : ∀ u, Row (w u)} {i j : ∀ u, Idx (w u)}

theorem inputSize (d : Fast k x (fun u => input (w u))) :
    Count k x (fun u => (w u).length) := (Count.len d).congr fun _ => input_length _

theorem isH (d : Fast k x (fun u => input (w u))) (l : Count k x (fun u => (i u).val)) :
    Check k x (fun u => (w u).get (i u) = Letter.H) := by
  apply Check.of_decide
  apply ((d.discard l).inspect (fun o => o.getD false)).congr
  intro u
  simp [input,List.head?_drop]

theorem near (p : Access k x (fun u => a u (i u))) (q : Access k x (fun u => a u (j u)))
    (s : Access k x (fun u => b u (i u))) (t : Access k x (fun u => b u (j u))) :
    Check k x (fun u => touches (a u) (b u) (i u) (j u)) :=
  (p.here.both (q.here.both ((Check.eq p.col.succ q.col).either
    (Check.eq q.col.succ p.col)))).either
    ((p.here.both (t.here.both (Check.eq p.col t.col))).either
      (q.here.both (s.here.both (Check.eq q.col s.col))))

def item {w : Word} (a b : Row w) (i j : Idx w) :=
  if w.get i = Letter.H ∧ w.get j = Letter.H ∧
    i.val+1 < j.val ∧ touches a b i j then 1 else 0

theorem item_sum {w : Word} (a b : Row w) :
    (∑ i, ∑ j, item a b i j) = gain a b := by
  rw [gain,Finset.sum_product]
  unfold hs
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w.get i = Letter.H
  · rw [ite_eq_left h,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases t : w.get j = Letter.H <;> simp [item,h,t,-List.get_eq_getElem]
  simp [item,h,-List.get_eq_getElem]

theorem ReadRow.weight (d : ReadRow k x w a) (e : ReadRow k x w b)
    (bits : Fast k x (fun u => input (w u))) : Count k x (fun u => gain (a u) (b u)) := by
  have cols : Counts k x (fun u i => ∑ j, item (a u) (b u) i j) := by
    apply Table.ofFn d.len
    intro W f y i src l
    apply Counts.sum (v := fun t j => item (a (f t)) (b (f t)) (i t) j)
    have len : Count (fun t => k (f t)) y (fun t => (w (f t)).length) := src.trans (d.len.pull f)
    apply Table.ofFn len
    intro V g z j sub r
    have source := sub.trans (src.pull g)
    let h := f ∘ g
    let u := fun t => i (g t)
    have num : Count (fun t => k (h t)) z (fun t => (u t).val) := sub.trans (l.pull g)
    have m := near (w := w ∘ h) (a := fun t => a (h t)) (b := fun t => b (h t))
      (i := u) (j := j) (d.get V h z u source num) (d.get V h z j source r)
      (e.get V h z u source num) (e.get V h z j source r)
    have hi := isH (w := w ∘ h) (i := u) (source.trans (bits.pull h)) num
    have hj := isH (w := w ∘ h) (i := j) (source.trans (bits.pull h)) r
    exact (hi.both (hj.both ((Check.lt num.succ r).both m))).choose
      (Count.const _ _ 1) (Count.const _ _ 0)
  exact cols.sum.congr fun u => item_sum _ _

end SquareFold.Sweep.Time
