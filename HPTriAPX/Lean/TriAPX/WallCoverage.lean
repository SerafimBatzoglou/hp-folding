module
public import TriAPX.Wall

/-! A scanned wall marker must be matched into its own insert list.
Every omitted wall index can be charged to an unscanned marker. -/
@[expose] public section
namespace TriAPX.Wall.Fits
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {E R d : ℤ} {W : Wall w}
  (h : W.Fits D E R)
include h

theorem order {i j : ℕ} (hi : i < W.n) (hj : j < W.n)
    {x y : Idx w} (hx : x ∈ block w (W.wall i)) (hy : y ∈ block w (W.copy j)) :
    (W.front = true → x.val < y.val) ∧ (W.front = false → y.val < x.val) := by
  have u := h.timed _ hi _ hx
  have v := h.inner _ hj _ hy
  unfold RoofData.WallTime at u
  split at u
  · rename_i e
    exact ⟨fun _ => lt_trans u.2.1 v.1,by simp [e]⟩
  rename_i e
  exact ⟨by simp [e],fun _ => lt_trans v.2 u.1⟩

variable (s : Scale E R d) (low : D.pair.onReturn D.patch.2)
  (reg : D.cycle.Registered D.time E R)
include s low reg

theorem mate {i : ℕ} (hi : i < W.n) {x y : Idx w}
    (hx : x ∈ block w (W.wall i)) (hy : y ∈ hs w) (adj : Adj (f.pos x) (f.pos y))
    (mark : root w y ∈ markers w) (ne : W.wall i ≠ root w y)
    (eq : (block w (W.wall i)).card = (block w (root w y)).card) :
    ∃ j < W.n, y ∈ block w (W.copy j) := by
  rcases W.reserved i hi _ mark eq with ⟨j,hj,u⟩|⟨j,hj,u⟩
  · have p : i ≠ j := fun v => ne ((congrArg W.wall v).trans u)
    have b : y ∈ block w (W.wall j) := mem_filter.mpr ⟨hy,u.symm⟩
    exact (D.cannot_touch s low reg (h.zone _ hi) (h.zone _ hj) (h.timed _ hi _ hx)
      (h.timed _ hj _ b) (h.spaced _ hi _ hj p) adj).elim
  exact ⟨j,hj,mem_filter.mpr ⟨hy,u.symm⟩⟩

theorem covers {i : ℕ} (hi : i < W.n) (m : W.wall i ∈ f.scan.biUnion roots) :
    ∃ j, (i,j) ∈ W.pairs f := by
  obtain ⟨a,ha,r⟩ := mem_biUnion.mp m
  obtain ⟨ct,ne,mark,eq⟩ := f.scanned ha
  obtain ⟨u,v,e,g⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ct
  simp only [roots,mem_insert,mem_singleton] at r
  rcases r with x|x
  · have b : a.1 ∈ block w (W.wall i) := mem_filter.mpr ⟨mem_hs.mpr u,x.symm⟩
    obtain ⟨j,hj,c⟩ := h.mate s low reg hi b (mem_hs.mpr v) e
      (mark (by simp [roots])) (by rwa [x]) (by rwa [x])
    have front : W.front = true := by
      by_contra! no
      have := (h.order hi hj b c).2 (by simpa using no)
      omega
    refine ⟨j,W.paired.mpr ⟨hi,hj,a,mem_filter.mpr ⟨ha,?_⟩⟩⟩
    simpa only [outerEnd,innerEnd,front,ite_true] using And.intro x.symm (mem_filter.mp c).2
  have b : a.2 ∈ block w (W.wall i) := mem_filter.mpr ⟨mem_hs.mpr v,x.symm⟩
  obtain ⟨j,hj,c⟩ := h.mate s low reg hi b (mem_hs.mpr u) e.symm
    (mark (by simp [roots])) (by rw [x]; exact ne.symm) (by rw [x]; exact eq.symm)
  have rear : W.front ≠ true := fun z => by have := (h.order hi hj b c).1 z; omega
  refine ⟨j,W.paired.mpr ⟨hi,hj,a,mem_filter.mpr ⟨ha,?_⟩⟩⟩
  simpa only [outerEnd,innerEnd,ite_eq_right rear] using And.intro x.symm (mem_filter.mp c).2

theorem count : W.n - (W.pairs f).card ≤ (W.omitted f).card := by
  classical
  have sub : W.sites ⊆ W.omitted f ∪ (W.pairs f).image (fun p => W.wall p.1) := by
    intro z hz
    by_cases hit : z ∈ f.scan.biUnion roots
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨j,hj⟩ := h.covers s low reg (mem_range.mp hi) hit
      exact mem_union_right _ (mem_image.mpr ⟨(i,j),hj,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hit⟩)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [W.count] at a
  omega

end TriAPX.Wall.Fits
