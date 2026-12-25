module

public import CubicHP.Plot

/-! Polynomial transducers for ordinary intervals, exchanges and turns. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Weave

variable {U : Type} {x : U → Bits} {n i j d s : U → ℕ} {t : U → ℤ}
    {p : U → Site} {b : U → Bool}

theorem Num.top (m : Num x n) : Num x (fun u => Weave.top (n u)) :=
  (m.div (Num.lit _ 2)).sub (Num.lit _ 1)

theorem Num.row (m : Num x n) (k : Num x i) : Num x (fun u => Weave.row (n u) (i u)) :=
  (k.cmp m.top).cond k ((m.sub (Num.lit _ 1)).sub k)

theorem Num.flip (m : Num x n) (k : Num x i) (c : Bool) :
    Test x (fun u => Weave.flip (n u) c (i u) = true) := by
  cases c
  · exact (k.cmp m.top).neg.iff fun _ => by simp [Weave.flip]
  exact (k.cmp m.top).iff fun _ => by simp [Weave.flip]

theorem Location.exchange (q : Test x (fun u => b u = true)) (h : Location x p) :
    Location x (fun u => Weave.exchange (b u) (p u)) :=
  q.loc (.xyz (h.second.add (.const _ 1)) h.first h.third) h

theorem Num.center (m : Num x n) (c : Bool) (k : Num x i) :
    Location x (fun u => Weave.center (n u) c (i u)) := by
  have r := (m.row k).signed
  exact Location.exchange (m.flip k c) (.xyz r r ((k.cmp m.top).signed (.const _ 0) (.const _ 1)))

theorem Location.orient (m : Num x n) (k : Num x i) (h : Location x p) :
    Location x (fun u => Weave.orient (n u) (i u) (p u)) := by
  have r := (m.row k).signed
  exact (k.cmp m.top).loc (.xyz (r.add h.first) (r.add h.second) h.third)
    (.xyz (r.sub h.second) (r.sub h.first) ((Signed.const _ 1).sub h.third))

theorem Location.place (m : Num x n) (c : Bool) (k : Num x i) (h : Location x p) :
    Location x (fun u => Weave.place (n u) c (i u) (p u)) :=
  Location.exchange (m.flip k c) (h.orient m k)

theorem Num.ladder (m : Num x d) (k : Num x j) :
    Location x (fun u => Weave.ladder (d u) (j u)) :=
  (k.lt (m.div (Num.lit _ 2))).loc (.xyz (.const _ 0) (.const _ 0) k.signed.neg)
    ((k.lt m).loc (.xyz (.const _ 0) (.const _ 1) ((k.signed.add (.const _ 1)).sub m.signed))
      (.const _ (1,1,0)))

theorem Num.ordinary (m : Num x n) (c : Bool) (r : Num x i) (h : Num x d) (k : Num x j) :
    Location x (fun u => Weave.ordinary (n u) c (i u) (d u) (j u)) :=
  Location.place m c r (h.ladder k)

theorem Num.link (z : ℤ) (h : Num x d) (k : Num x j) :
    Location x (fun u => Weave.link z (d u) (j u)) :=
  (k.cmp (h.div (Num.lit _ 2))).loc (.xyz (.const _ 1) k.signed.neg (.const _ z))
    (.xyz (.const _ 0) (k.signed.sub h.signed) (.const _ z))

theorem Signed.ac (r : Signed x t) (m : Num x s) (k : Num x j) :
    Location x (fun u => Weave.ac (t u) (s u) (j u)) := by
  have u := r.add (.const _ 1)
  have v : Num x (fun a => 2*s a) := (Num.lit _ 2).mul m
  apply (k.cmp m).loc (.xyz r (r.add k.signed) (.const _ 0))
  apply (k.cmp v).loc (.xyz u (((r.add m.signed.twice).add (.const _ 1)).sub k.signed) (.const _ 0))
  exact (k.eq v.succ).loc (.xyz u u (.const _ 1)) (.xyz u r (.const _ 1))

theorem Signed.bd (r : Signed x t) (m : Num x s) (k : Num x j) :
    Location x (fun u => Weave.bd (t u) (s u) (j u)) := by
  have u := r.add (.const _ 1)
  have z := r.add (.const _ 2)
  have v : Num x (fun a => 2*s a) := (Num.lit _ 2).mul m
  apply (k.cmp m).loc (.xyz (u.add k.signed) r (.const _ 0))
  apply (k.cmp v).loc (.xyz ((z.add m.signed.twice).sub k.signed) u (.const _ 0))
  apply (k.eq v.succ).loc (.xyz z u (.const _ 1))
  apply (k.eq (v.add (Num.lit _ 2))).loc (.xyz z u (.const _ 2))
  apply (k.eq (v.add (Num.lit _ 3))).loc (.xyz u u (.const _ 2))
  apply (k.eq (v.add (Num.lit _ 4))).loc (.xyz r u (.const _ 2))
  exact (k.eq (v.add (Num.lit _ 5))).loc (.xyz r u (.const _ 1)) (.xyz r r (.const _ 1))

theorem Num.turn (m : Num x n) (c : Bool) (h : Num x d) (k : Num x j) :
    Location x (fun u => Weave.turn (n u) c (d u) (j u)) := by
  cases c
  · exact m.top.signed.ac (Num.div (h.sub (Num.lit _ 2)) (Num.lit _ 2)) k
  exact m.top.signed.bd (Num.div (h.sub (Num.lit _ 6)) (Num.lit _ 2)) k

end CubicHP.Ratio.Cost
