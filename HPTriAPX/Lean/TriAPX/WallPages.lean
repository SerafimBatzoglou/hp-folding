module
public import TriAPX.WallCoverage

/-! Every link of one wall crosses the same frame contact. Two
inversions of the intended order would thus alternate on one page. -/
@[expose] public section
namespace TriAPX.Wall
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {E R : ℤ} {W : Wall w}
  {i j k l : ℕ} {a b : Edge w}

theorem in_roots (m : a ∈ W.links f i j) :
    W.wall i ∈ roots a ∧ W.copy j ∈ roots a := by
  obtain ⟨_,x,y⟩ := mem_filter.mp m
  rw [←x,←y]
  unfold outerEnd innerEnd
  split <;> simp [roots]

theorem unequal (hi : i < W.n) (hj : j < W.n) (hk : k < W.n) (hl : l < W.n)
    (m : a ∈ W.links f i j) (n : b ∈ W.links f k l) (ne : (i,j) ≠ (k,l)) :
    i ≠ k ∧ j ≠ l := by
  have d : a ≠ b := by
    intro e
    subst b
    obtain ⟨_,r,t⟩ := mem_filter.mp m
    obtain ⟨_,u,v⟩ := mem_filter.mp n
    exact ne (Prod.ext (W.wall_inj hi hk (r.symm.trans u)) (W.copy_inj hj hl (t.symm.trans v)))
  have no := disjoint_left.mp (f.scan_unique (W.link_info m).1 (W.link_info n).1 d)
  obtain ⟨x,y⟩ := in_roots m
  obtain ⟨z,t⟩ := in_roots n
  exact ⟨fun e => no x (e.symm ▸ z),fun e => no y (e.symm ▸ t)⟩

namespace Fits
variable {s : ℕ} (h : W.Fits D E R) (tail : Tailed w s)
variable (low : D.pair.onReturn D.patch.2)
include h tail low

theorem different (hi : i < W.n) (hj : j < W.n) (m : a ∈ W.links f i j) :
    f.page a ≠ f.page (if W.front then D.pair.b else D.pair.a) := by
  obtain ⟨v,x,y,_⟩ := W.link_info m
  have p := h.timed _ hi _ x
  have q := h.inner _ hj _ y
  have ha := (f.scanned v).1
  by_cases front : W.front = true
  · simp only [RoofData.WallTime,outerEnd,innerEnd,front,ite_true] at p q ⊢
    have last : a.2 < D.pair.b.2 := lt_of_lt_of_le q.2 (Fin.le_def.mpr (low.1.trans low.2))
    exact f.two_pages tail ha D.pair.hb ⟨p.2.1,q.1,last⟩
  simp only [RoofData.WallTime,outerEnd,innerEnd,ite_eq_right front] at p q ⊢
  exact Ne.symm (f.two_pages tail D.pair.ha ha
    ⟨lt_trans D.pair.start q.1,q.2,p.1⟩)

theorem same (hi : i < W.n) (hj : j < W.n) (hk : k < W.n) (hl : l < W.n)
    (m : a ∈ W.links f i j) (n : b ∈ W.links f k l) : f.page a = f.page b := by
  have t := h.different tail low hi hj m
  have u := h.different tail low hk hl n
  cases e : (f.page (if W.front then D.pair.b else D.pair.a)) <;>
    rw [e] at t u <;> cases x : f.page a <;> cases y : f.page b <;> simp_all

end Fits
end TriAPX.Wall
