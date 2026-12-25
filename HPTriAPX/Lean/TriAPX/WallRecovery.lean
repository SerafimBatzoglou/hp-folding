module
public import TriAPX.WallDamage

/-! Recover the prescribed contact, its location and its order on
the backbone for every good index. Large groups cannot be lost. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {W V : Wall w}
  {E R d : ℤ} {s k : ℕ}

namespace Wall

theorem locate (h : W.Fits D E R) (scale : Scale E R d)
    (low : D.pair.onReturn D.patch.2) (reg : D.cycle.Registered D.time E R)
    {i : ℕ} (hi : i < W.n) {a : Edge w} (chosen : W.chosen f i = some a) :
    a ∈ f.scan ∧ W.outerEnd a ∈ block w (W.wall i) ∧ W.innerEnd a ∈ block w (W.copy i) ∧
    D.pair.b.1 < W.innerEnd a ∧ W.innerEnd a < D.pair.a.2 ∧
    gauge (D.locate E R (W.outerEnd a)-(W.x i,0)) < 10*E ∧
    gauge (D.locate E R (W.innerEnd a)-(W.x i,0)) < 10*E+1 := by
  obtain ⟨v,x,y,step,_⟩ := W.link_info (chosen_mem chosen)
  have r := h.inner i hi _ y
  have t := h.timed i hi _ x
  have z := h.zone i hi
  exact ⟨v,x,y,r.1,r.2,D.wall_location scale low reg z t,D.mate_location scale low reg z t step⟩

theorem ordered (cap : Isolated w) {i j : ℕ} (hi : i < W.n) (hj : j < W.n) (lt : i < j)
    {a b : Edge w} (ca : W.chosen f i = some a) (cb : W.chosen f j = some b) :
    (W.outerEnd a).val < (W.outerEnd b).val ∧ (W.innerEnd b).val < (W.innerEnd a).val := by
  obtain ⟨_,x,y,_⟩ := W.link_info (chosen_mem ca)
  obtain ⟨_,p,q,_⟩ := W.link_info (chosen_mem cb)
  refine ⟨index_order cap (mem_filter.mp x).1 (mem_filter.mp p).1 ?_,
    index_order cap (mem_filter.mp q).1 (mem_filter.mp y).1 ?_⟩
  · rw [(mem_filter.mp x).2,(mem_filter.mp p).2]
    exact W.rising i hi j hj lt
  rw [(mem_filter.mp q).2,(mem_filter.mp y).2]
  exact W.falling i hi j hj lt

theorem survives {S : Finset ℕ} (sub : S ⊆ range W.n) (many : (W.bad f).card < S.card) :
    ∃ i ∈ S, ∃ a, W.chosen f i = some a := by
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card many
  exact ⟨i,hi,(W.chosen_iff (mem_range.mp (sub hi))).mp out⟩

end Wall

/-- The sum of the two bad-anchor counts is at most 44/3 times
the doubled deficit, hence at most 30 times the ordinary deficit. -/
theorem Roof.anchors (U : Roof w k) (cap : Isolated w) (odd : OddBlocks w)
    (tail : Tailed w s) (sz : U.Sized E R) (got : U.recover cap odd tail f = some D)
    (front : W.front = true) (rear : V.front = false)
    (x : W.Fits D E R) (y : V.Fits D E R) :
    3*((W.bad f).card + (V.bad f).card) ≤ 44*deficit f ∧
    ∀ L : Wall w, L = W ∨ L = V → ∀ i < L.n, i ∉ L.bad f →
      ∃ a, L.chosen f i = some a ∧ a ∈ f.scan ∧
      L.outerEnd a ∈ block w (L.wall i) ∧ L.innerEnd a ∈ block w (L.copy i) ∧
      D.pair.b.1 < L.innerEnd a ∧ L.innerEnd a < D.pair.a.2 ∧
      gauge (D.locate E R (L.outerEnd a)-(L.x i,0)) < 10*E ∧
      gauge (D.locate E R (L.innerEnd a)-(L.x i,0)) < 10*E+1 := by
  have r := U.recover_spec cap odd tail sz got
  have scale := Scale.of_size (sz.unit 2).minimum (sz.unit 2).large
  refine ⟨Wall.damage x y front rear cap odd tail scale r.lower r.map,?_⟩
  intro L hl i hi good
  have fit : L.Fits D E R := by rcases hl with rfl|rfl <;> assumption
  obtain ⟨a,ha⟩ := (L.chosen_iff hi).mp good
  exact ⟨a,ha,Wall.locate fit scale r.lower r.map hi ha⟩

end TriAPX
