module
public import TriAPX.ChordSides

/-! Instantiate a chord using actual selected edges. The floor
uses groups of size 100 times the number of clauses. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {W V : Wall w}
  {E R : ℤ} {s k i j : ℕ}

structure Placed (D : RoofData f) (C : Chord D.pair) (E R x y : ℤ) : Prop where
  right : target R x
  left : target R y
  front : D.WallTime true C.x.1 x E
  rear : D.WallTime false C.y.2 y E
  distinct : C.x.2 ≠ C.y.1

theorem Wall.chord (lower : D.pair.onReturn D.patch.2)
    (front : W.front = true) (rear : V.front = false)
    (x : W.Fits D E R) (y : V.Fits D E R) (hi : i < W.n) (hj : j < V.n)
    {a b : Edge w} (ca : W.chosen f i = some a) (cb : V.chosen f j = some b) :
    ∃ C : Chord D.pair, C.x = a ∧ C.y = b ∧ Placed D C E R (W.x i) (V.x j) := by
  obtain ⟨u,r,l,_⟩ := W.link_info (chosen_mem ca)
  obtain ⟨v,t,m,_⟩ := V.link_info (chosen_mem cb)
  have p := x.timed i hi _ r
  have q := y.timed j hj _ t
  have h := x.inner i hi _ l
  have g := y.inner j hj _ m
  simp only [Wall.outerEnd,Wall.innerEnd,front,rear,ite_true,Bool.false_eq_true,ite_false] at p q h g
  have p' := p
  have q' := q
  simp only [RoofData.WallTime,ite_true,Bool.false_eq_true,ite_false] at p' q'
  have endpt : b.2 ≤ D.pair.b.2 := le_trans q'.2.1 (Fin.le_def.mpr lower.2)
  let C : Chord D.pair := ⟨a,b,(f.scanned u).1,(f.scanned v).1,
    ⟨p'.1,p'.2.1⟩,⟨q'.1,endpt⟩,h,g⟩
  refine ⟨C,rfl,rfl,x.zone i hi,y.zone j hj,p,q,?_⟩
  have ne : a ≠ b := fun e => (lt_trans p'.2.1 g.1).ne (congrArg Prod.fst e)
  have sep := disjoint_left.mp (f.scan_unique u v ne)
  change a.2 ≠ b.1
  intro eq
  apply sep (a := root w a.2)
  · simp [roots]
  simp [eq,roots]

theorem Roof.floor_contacts (U : Roof w k) (cap : Isolated w) (odd : OddBlocks w)
    (tail : Tailed w s) (sz : U.Sized E R) (got : U.recover cap odd tail f = some D)
    (front : W.front = true) (rear : V.front = false)
    (x : W.Fits D E R) (y : V.Fits D E R)
    {n : ℕ} (small : deficit f < 2*n)
    {S T : Finset ℕ} (subS : S ⊆ range W.n) (subT : T ⊆ range V.n)
    (manyS : 100*n ≤ S.card) (manyT : 100*n ≤ T.card) :
    ∃ i ∈ S, ∃ j ∈ T, ∃ C : Chord D.pair,
      W.chosen f i = some C.x ∧ V.chosen f j = some C.y ∧
      Placed D C E R (W.x i) (V.x j) := by
  have damage := (U.anchors cap odd tail sz got front rear x y).1
  obtain ⟨i,hi,a,ca⟩ := W.survives (f := f) subS (by omega)
  obtain ⟨j,hj,b,cb⟩ := V.survives (f := f) subT (by omega)
  obtain ⟨C,rfl,rfl,p⟩ := Wall.chord (U.recover_spec cap odd tail sz got).lower front rear x y
    (mem_range.mp (subS hi)) (mem_range.mp (subT hj)) ca cb
  exact ⟨i,hi,j,hj,C,ca,cb,p⟩

end TriAPX
