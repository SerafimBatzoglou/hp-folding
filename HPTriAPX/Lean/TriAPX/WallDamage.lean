module
public import TriAPX.WallOrder

/-! The two walls consume one shared omission budget. A diagonal
entry of the partial matching is exactly an intended anchor contact. -/
@[expose] public section
namespace TriAPX.Wall
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {W V : Wall w} {E R d : ℤ} {s : ℕ}

def bad (W : Wall w) (f : Fold w) := holes W.n (W.pairs f)

theorem omitted_sub (W : Wall w) (f : Fold w) :
    W.omitted f ⊆ markers w \ f.scan.biUnion roots := by
  intro z hz
  obtain ⟨m,k⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact mem_sdiff.mpr ⟨W.marked i (mem_range.mp hi),k⟩

theorem owns (W : Wall w) {i : ℕ} (hi : i < W.n) : W.wall i ∈ block w (W.wall i) := by
  have a := (mem_filter.mp (W.marked i hi)).1
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,root_start a⟩

theorem separated (a : W.Fits D E R) (b : V.Fits D E R)
    (x : W.front = true) (y : V.front = false) : Disjoint W.sites V.sites := by
  apply disjoint_left.mpr
  intro z hz k
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,eq⟩ := mem_image.mp k
  have l := a.timed _ (mem_range.mp hi) _ (W.owns (mem_range.mp hi))
  have r := b.timed _ (mem_range.mp hj) _ (V.owns (mem_range.mp hj))
  simp only [RoofData.WallTime,x,y,ite_true,Bool.false_eq_true,ite_false,eq] at l r
  have lt : W.wall i < D.pair.a.2 := lt_trans l.2.1 D.pair.overlap
  exact lt.asymm r.1

theorem omitted_total (a : W.Fits D E R) (b : V.Fits D E R)
    (x : W.front = true) (y : V.front = false) (cap : Isolated w) (odd : OddBlocks w) :
    (W.omitted f).card + (V.omitted f).card ≤ 11*deficit f := by
  have g : Disjoint (W.omitted f) (V.omitted f) :=
    (separated a b x y).mono sdiff_subset sdiff_subset
  rw [←card_union_of_disjoint g]
  exact (card_le_card (union_subset (W.omitted_sub f) (V.omitted_sub f))).trans
    (f.extract cap odd).2.2.2

theorem damage (a : W.Fits D E R) (b : V.Fits D E R)
    (x : W.front = true) (y : V.front = false)
    (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (scale : Scale E R d) (low : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R) :
    3*((W.bad f).card + (V.bad f).card) ≤ 44 * deficit f := by
  have := omitted_total a b x y cap odd
  have := a.accuracy cap tail low
  have := b.accuracy cap tail low
  have := a.count scale low reg
  have := b.count scale low reg
  unfold bad
  omega

theorem good {i : ℕ} (hi : i < W.n) :
    i ∉ W.bad f ↔ (W.links f i i).Nonempty := by
  simp [bad,holes,hi,W.paired,Finset.nonempty_iff_ne_empty]

def chosen (W : Wall w) (f : Fold w) (i : ℕ) : Option (Edge w) :=
  if h : (W.links f i i).Nonempty then some (pickEdge _ h) else none

theorem chosen_iff {i : ℕ} (hi : i < W.n) :
    i ∉ W.bad f ↔ ∃ a, W.chosen f i = some a := by
  rw [good hi,chosen]
  split <;> simp_all

theorem chosen_mem {i : ℕ} {a : Edge w} (eq : W.chosen f i = some a) :
    a ∈ W.links f i i := by
  unfold chosen at eq
  split at eq
  · rename_i h
    obtain rfl := Option.some.inj eq
    exact (pickEdge_spec _ h).1
  contradiction

end TriAPX.Wall
