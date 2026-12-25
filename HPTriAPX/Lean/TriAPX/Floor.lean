module
public import TriAPX.FloorScale

/-! Floor protection straight from the deficit assumption. The length
and ordering hypotheses below are on indices of the spelled word. -/
@[expose] public section
namespace TriAPX
open Finset

structure Floor {w : Word} (W V : Wall w) (n : ℕ) (M T q : ℤ) where
  right : Finset ℕ
  left : Finset ℕ
  front : W.front = true
  rear : V.front = false
  rsub : right ⊆ range W.n
  lsub : left ⊆ range V.n
  rsize : 100*n ≤ right.card
  lsize : 100*n ≤ left.card
  cost : ∀ i ∈ right, ∀ j ∈ left, ∀ a ∈ block w (W.copy i), ∀ b ∈ block w (V.copy j),
    |(a.val : ℤ)-b.val| ≤ W.x i - V.x j + floorAllowance M T q
  start : ℕ
  afterR : ∀ i ∈ right, ∀ a ∈ block w (W.copy i), a.val < start
  afterL : ∀ j ∈ left, ∀ b ∈ block w (V.copy j), b.val < start

namespace Floor
variable {w : Word} {f : Fold w} {W V : Wall w} {n k s : ℕ}
    {E R M m T q : ℤ} (F : Floor W V n M T q) (U : Roof w k)

def zone (i : Idx w) := F.start ≤ i.val ∧ i.val < (U.unit 2).slit

theorem protect (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (sz : U.Sized E R) (sizes : FloorScale E R M m T q)
    (guards : 200*n ≤ k) (small : deficit f < 2*n)
    (timing : ∀ D, U.Recovered (f := f) D E R → W.Fits D E R ∧ V.Fits D E R) :
    ∃ D, U.recover cap odd tail f = some D ∧ U.Recovered D E R ∧
      (∀ i, F.zone U i → inBand M m (D.locate E R i).2) ∧
      ∀ B : ContactPair f, F.start ≤ B.a.1.val → B.last.val < (U.unit 2).slit →
        ∀ z ∈ B.circuit.disk, inBand M m (D.cycle.roofMap D.time E R z).2 := by
  obtain ⟨D,got,r⟩ := U.obtain_data (f := f) cap odd tail sz (by omega)
  obtain ⟨x,y⟩ := timing D r
  obtain ⟨i,hi,j,hj,C,u,v,p⟩ := U.floor_contacts cap odd tail sz got F.front F.rear
    x y small F.rsub F.lsub F.rsize F.lsize
  have a := (W.link_info (Wall.chosen_mem u)).2.2.1
  have b := (V.link_info (Wall.chosen_mem v)).2.2.1
  simp only [Wall.innerEnd,F.front,F.rear,ite_true,Bool.false_eq_true,ite_false] at a b
  have scale := Scale.of_size (sz.unit 2).minimum (sz.unit 2).large
  obtain ⟨ins,disks⟩ := p.normalized scale r.lower r.map tail sizes (F.cost i hi j hj _ a _ b)
  have l : C.hi.val < F.start := by
    rw [Chord.hi,Fin.val_max]
    exact max_lt (F.afterR i hi _ a) (F.afterL j hj _ b)
  have t : (U.unit 2).slit ≤ D.pair.a.2.val :=
    (r.selected 2).ends.2.2.1.trans (min_le_left _ _)
  exact ⟨D,got,r,fun i h => ins i (l.trans_le h.1) (h.2.trans_le t),
    fun B lo up => disks B (l.trans_le lo) (up.trans_le t)⟩

end Floor
end TriAPX
