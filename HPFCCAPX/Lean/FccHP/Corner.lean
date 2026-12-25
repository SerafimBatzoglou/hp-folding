module

public import FccHP.Balanced

/-! Two adjacent marks cannot both see a full pair outside their triangle. -/
@[expose] public section
namespace FccHP
variable {w : Word} {x y a b z t : Site}

theorem adj_translate (v x y : Site) : Adj (x+v) (y+v) ↔ Adj x y := by
  simp only [Adj, add_sub_add_right_eq_sub]

/-- Translate a tetrahedron so that the last vertex lands on the first.
The displaced first vertex is beyond the reach of either middle vertex. -/
theorem Tet.opposite (q : Tet x y a b) :
    ∃ p r c, Tet x p r c ∧ p ∈ common x y ∧ r ∈ common x a ∧
      ¬ Touch y c ∧ ¬ Touch a c := by
  let v := x-b
  have adv {l k : Site} : Adj l k → Adj (l+v) (k+v) := (adj_translate v l k).mpr
  have bx : b+v = x := by unfold v; abel
  have base {k : Site} (i : Adj k b) : Adj x (k+v) := bx ▸ adv (adj_symm i)
  have along (k : Site) : Adj k (k+v) := adj_add (adj_symm q.xb) k
  have far {k : Site} (h : Adj x k) (i : Adj k b) : ¬ Touch k (x+v) := by
    have finite : ∀ d ∈ dirs, ∀ e ∈ dirs, Adj d e → ¬ Touch d (-e) := by decide +kernel
    rw [← touch_sub x k (x+v),add_sub_cancel_left]
    simpa only [v,neg_sub] using finite _ h _ q.xb ((adj_sub x k b).mpr i)
  exact ⟨y+v,a+v,x+v,⟨base q.yb,base q.ab,along x,adv q.ya,adv (adj_symm q.xy),
    adv (adj_symm q.xa)⟩,mem_common.mpr ⟨base q.yb,along y⟩,
    mem_common.mpr ⟨base q.ab,along a⟩,far q.xy q.yb,far q.xa q.ab⟩

namespace Fold
variable {f : Fold w}

/-- Goodness at all sites at most two steps from the center, including itself. -/
def Clear (f : Fold w) (x : Site) := ∀ u, Touch x u → f.NearGood u

theorem Clear.near (g : f.Clear x) : f.NearGood x := g x (Or.inl rfl)
theorem Clear.self (g : f.Clear x) : f.Good x := g.near.self
theorem Clear.at_adj (g : f.Clear x) (a : Adj x y) : f.NearGood y := g y (Or.inr a)

theorem Clear.pair (g : f.Clear x) (q : Tet x y a b) (h : f.Opp x y)
    (o : f.Opp x a) : f.Opp x b := by
  rcases o.either b with i|i
  · exact i
  · exact (no_balanced q g.near (g.at_adj q.xy) (g.at_adj q.xa) (g.at_adj q.xb) h i).elim

theorem Clear.full (g : f.Clear x) (m : y ∈ f.marks x) (n : z ∈ f.marks x) (ne : y ≠ z)
    (o : t ∈ f.opps x) (touch : Touch y t) (miss : ¬ Touch z t) :
    ∀ p ∈ common x y, f.Opp x p := by
  obtain ⟨b,q⟩ := complete_triangle (mark_adj m) (mark_adj n) (g.self.double m n ne).1
  obtain ⟨l,r,d⟩ := q.other
  obtain ⟨xt,ot⟩ := f.mem_opps.mp o
  have yt := touch.resolve_left (fun e => miss (e.symm ▸ Or.inr (adj_symm q.ya)))
  have extra : t = l ∨ t = r :=
    ((d.cases (mem_common.mpr ⟨xt,yt⟩)).resolve_left
      (fun e => miss (Or.inl e))).resolve_left (fun e => miss (Or.inr (e.symm ▸ q.ab)))
  have ext : f.Opp x l ∧ f.Opp x r := by
    rcases extra with h|h
    · have left : f.Opp x l := h ▸ ot
      exact ⟨left,g.pair d.second (mark_opp m) left⟩
    · have right : f.Opp x r := h ▸ ot
      exact ⟨g.pair d.second.flip (mark_opp m) right,right⟩
  intro p hp
  rcases d.cases hp with rfl|rfl|rfl|rfl
  · exact mark_opp n
  · exact g.self.fourth q m n
  · exact ext.1
  · exact ext.2

theorem Clear.no_both (g : f.Clear x) (m : y ∈ f.marks x) (n : z ∈ f.marks x) (ne : y ≠ z)
    (left : ∀ p ∈ common x y, f.Opp x p) (right : ∀ p ∈ common x z, f.Opp x p) : False := by
  obtain ⟨b,q⟩ := complete_triangle (mark_adj m) (mark_adj n) (g.self.double m n ne).1
  obtain ⟨p,r,c,d,hp,hr,ny,nz⟩ := q.opposite
  rcases (right _ hr).either c with h|h
  · obtain ⟨u,mu,hit⟩ := g.self.covers (f.mem_opps.mpr ⟨d.xb,h⟩)
    have e := same_other_mark n mu m (fun e => nz (e ▸ hit)) ne
    exact ny (e ▸ hit)
  · exact no_balanced d g.near (g.at_adj d.xy) (g.at_adj d.xa) (g.at_adj d.xb) (left _ hp) h

/-- Although at a singleton two marks may be present, some single marked
direction sees every opposite neighbor in the closed link. -/
theorem Clear.central (g : f.Clear x) (o : y ∈ f.opps x) :
    ∃ z ∈ f.marks x, ∀ t ∈ f.opps x, Touch z t := by
  obtain ⟨a,m,_⟩ := g.self.covers o
  by_contra! fail
  obtain ⟨u,ou,nu'⟩ := fail a m
  have nu : ¬ Touch a u := not_or.mpr nu'
  obtain ⟨b,n,bu⟩ := g.self.covers ou
  have ne : a ≠ b := fun e => nu (e.symm ▸ bu)
  obtain ⟨v,ov,nv'⟩ := fail b n
  have nv : ¬ Touch b v := not_or.mpr nv'
  obtain ⟨c,l,cv⟩ := g.self.covers ov
  have e := same_other_mark n l m (fun e => nv (e ▸ cv)) ne
  exact g.no_both m n ne (g.full m n ne ov (e ▸ cv) nv) (g.full n m (Ne.symm ne) ou bu nu)

end Fold
end FccHP
