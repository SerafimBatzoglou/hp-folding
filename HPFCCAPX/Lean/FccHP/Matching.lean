module

public import FccHP.Tetra
public import FccHP.Loss

/-! A tetrahedron with two sites of each color cannot have two internal
marks when all four vertices are good. -/
@[expose] public section
namespace FccHP

variable {w : Word} {x y a b z t u v : Site}

theorem Other.swap (h : Other x y a b z t) : Other y x a b z t :=
  ⟨h.first.swap,h.second.swap,h.za,h.zb,h.ta,h.tb⟩

namespace Fold
variable {f : Fold w}

theorem Opp.not_both (h : f.Opp x y) (p : f.Opp x z) (q : f.Opp y z) : False := by
  unfold Opp at *
  by_cases a : x ∈ f.black <;> by_cases b : y ∈ f.black <;> simp_all

theorem Opp.either (h : f.Opp x y) (z : Site) : f.Opp x z ∨ f.Opp y z := by
  unfold Opp at *
  exact or_iff_not_imp_left.mpr fun p q => h ((not_not.mp p).trans q.symm)

theorem mark_adj (m : y ∈ f.marks x) : Adj x y :=
  (f.mem_opps.mp (f.marks_subset x m)).1

theorem mark_opp (m : y ∈ f.marks x) : f.Opp x y :=
  (f.mem_opps.mp (f.marks_subset x m)).2

theorem same_other_mark (m : b ∈ f.marks y) (l : u ∈ f.marks y) (r : v ∈ f.marks y)
    (p : u ≠ b) (q : v ≠ b) : u = v := by
  by_contra diff
  have sub : ({u,v,b} : Finset Site) ⊆ f.marks y := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨l,r,m⟩
  have le := (Finset.card_le_card sub).trans (f.marks_le y)
  simp [p,q,diff] at le

/-- The fourth site opposite the marked corner has to be its opposite color. -/
theorem Good.fourth (gx : f.Good x) (q : Tet x y a b)
    (m : y ∈ f.marks x) (n : a ∈ f.marks x) : f.Opp x b :=
  (f.mem_opps.mp ((gx.double m n (Adj.ne q.ya)).2
    (mem_shared.mpr ⟨q.xb,Or.inr q.yb,Or.inr q.ab⟩))).2

theorem Good.matching (gx : f.Good x) (q : Tet x y a b)
    (m : y ∈ f.marks x) (split : f.Opp a b) : a ∉ f.marks x ∧ b ∉ f.marks x :=
  ⟨fun n => split.not_both (f.opp_symm (mark_opp n)) (f.opp_symm (gx.fourth q m n)),
   fun n => split.not_both (f.opp_symm (gx.fourth q.flip m n)) (f.opp_symm (mark_opp n))⟩

/-- With a split pair on one tetrahedron, any second mark forces the
opposite pair through the same edge to be monochromatic. -/
theorem Good.other_color (gx : f.Good x) (d : Other x y a b z t)
    (m : y ∈ f.marks x) (split : f.Opp a b)
    (extra : ∃ u ∈ f.marks x, u ≠ y) : f.Opp x z := by
  obtain ⟨u,n,ne⟩ := extra
  have c : u ∈ common x y :=
    mem_common.mpr ⟨mark_adj n,(gx.double m n (Ne.symm ne)).1⟩
  obtain ⟨l,r⟩ := gx.matching d.first m split
  rcases d.cases c with e|e|e|e
  · exact (l (e ▸ n)).elim
  · exact (r (e ▸ n)).elim
  · exact e ▸ mark_opp n
  · exact gx.fourth d.second.flip m (e ▸ n)

/-- If x and y are opposite and y marks b, the marks of x cannot
be confined to a. In particular a mark from x to a needs a second mark. -/
theorem must_double (gx : f.Good x) (gy : f.Good y) (q : Tet x y a b)
    (cross : f.Opp x y) (my : b ∈ f.marks y) :
    ∃ u ∈ f.marks x, u ≠ a := by
  by_contra! only
  obtain ⟨z,t,d⟩ := q.other
  obtain ⟨az,bz⟩ := q.separate d.second.left d.za d.zb
  obtain ⟨at',bt⟩ := q.separate d.second.right d.ta d.tb
  have force {r : Site} (c : r ∈ common x y) (na : ¬ Touch a r)
      (nb : ¬ Touch b r) : ∃ u ∈ f.marks y, u ≠ b ∧ Touch u r := by
    obtain ⟨xr,yr⟩ := mem_common.mp c
    have op : f.Opp y r := by
      rcases cross.either r with h|h
      · obtain ⟨u,m,hit⟩ := gx.covers (f.mem_opps.mpr ⟨xr,h⟩)
        exact (na ((only u m) ▸ hit)).elim
      · exact h
    obtain ⟨u,m,hit⟩ := gy.covers (f.mem_opps.mpr ⟨yr,op⟩)
    exact ⟨u,m,fun e => nb (e ▸ hit),hit⟩
  obtain ⟨u,mu,nu,uz⟩ := force d.second.left az bz
  obtain ⟨v,mv,nv,vt⟩ := force d.second.right at' bt
  obtain rfl := same_other_mark my mu mv nu nv
  have flipTouch {j k : Site} (h : Touch j k) : Touch k j :=
    h.elim (fun e => Or.inl e.symm) (fun adj => Or.inr (adj_symm adj))
  have h : u ∈ shared y z t :=
    mem_shared.mpr ⟨mark_adj mu,flipTouch uz,flipTouch vt⟩
  rw [d.second.swap.pivot.flip.shared_eq] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  have bu := (gy.double my mu (Ne.symm nu)).1
  rcases h with e|e|e
  · exact bz (Or.inr (e ▸ bu))
  · exact bt (Or.inr (e ▸ bu))
  · have m : x ∈ f.marks y := e ▸ mu
    exact (Adj.ne q.ya) (only y (f.marks_symm m))

theorem no_two_marks (q : Tet x y a b)
    (gx : f.Good x) (gy : f.Good y) (ga : f.Good a) (gb : f.Good b)
    (cross : f.Opp x y) (mx : a ∈ f.marks x) (my : b ∈ f.marks y) : False := by
  have split : f.Opp a b := by
    rcases (mark_opp mx).either b with h|h
    · exact (cross.not_both h (mark_opp my)).elim
    · exact h
  have l := must_double gx gy q cross my
  have r := must_double ga gb q.exchange split (f.marks_symm my)
  obtain ⟨z,t,d⟩ := q.pivot.other
  have one := gx.other_color d mx (mark_opp my) l
  have two := ga.other_color d.swap (f.marks_symm mx) (mark_opp my) r
  exact (mark_opp mx).not_both one two

end Fold
end FccHP
