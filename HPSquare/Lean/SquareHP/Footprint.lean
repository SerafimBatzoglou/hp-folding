module

public import SquareHP.Pool

/-! The two contacts from each full B site have distinct endpoints, even
    when pooled over the whole B row. Only two neighboring rows are possible. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open SimpleGraph
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
    {x y z : HPos B.schedule.tape.word} {b m o : ℕ}

theorem adj_comp (a : f.graph.Adj x y) :
    f.graph.connectedComponentMk x = f.graph.connectedComponentMk y :=
  ConnectedComponent.connectedComponentMk_eq_of_adj a

theorem hit_exists (b : ℕ) : ∃ U : Finset (HPos B.schedule.tape.word),
    (∀ i, i ∈ U ↔ ∃ y, B.lineNo y = b ∧ f.Full y ∧ f.graph.Adj y i) ∧
    U.card = 2*(B.healthy f b).card := by
  refine ⟨(B.healthy f b).biUnion (fun i => f.graph.neighborFinset i),?_,?_⟩
  · intro i
    simp only [Finset.mem_biUnion,B.mem_healthy,mem_neighborFinset,and_assoc]
  have sep : (↑(B.healthy f b) : Set _).PairwiseDisjoint (fun i => f.graph.neighborFinset i) := by
    intro i hi j hj ne
    obtain ⟨ri,di⟩ := (B.mem_healthy f).mp hi
    obtain ⟨rj,dj⟩ := (B.mem_healthy f).mp hj
    apply Finset.disjoint_left.mpr
    intro k u v
    rw [mem_neighborFinset] at u v
    exact ne (B.unique_full f di dj (ri.trans rj.symm)
      ((B.adj_comp f u).trans (B.adj_comp f v).symm))
  have h (i) (hi : i ∈ B.healthy f b) : (f.graph.neighborFinset i).card = 2 := by
    rw [card_neighborFinset_eq_degree,f.degree]
    exact ((B.mem_healthy f).mp hi).2
  rw [Finset.card_biUnion sep,Finset.sum_congr rfl h]
  simp [mul_comm]

noncomputable def hit (b : ℕ) := (B.hit_exists f b).choose

theorem mem_hit : x ∈ B.hit f b ↔ ∃ y, B.lineNo y = b ∧ f.Full y ∧ f.graph.Adj y x :=
  (B.hit_exists f b).choose_spec.1 x

theorem hit_size (b : ℕ) : (B.hit f b).card = 2*(B.healthy f b).card :=
  (B.hit_exists f b).choose_spec.2

def Flank (b m o : ℕ) : Prop := (b+1 = m ∧ o+1 = b) ∨ (m+1 = b ∧ b+1 = o)

theorem sides_of (low : 672*(s.ceiling-f.score) < s.mobile) (fl : Flank b m o)
    (r : B.lineNo y = b) (a : f.graph.Adj y x) : B.lineNo x = m ∨ B.lineNo x = o := by
  have := B.all_adjacent f low a
  unfold Flank at fl
  omega

theorem missed (low : 672*(s.ceiling-f.score) < s.mobile) (fl : Flank b m o)
    (hm : m ≤ 20) (ho : o ≤ 20) (em : s.width m = s.width b) (eo : s.width o = s.width b) :
    (B.pool m \ B.hit f b).card ≤ 2*B.loss f b := by
  let U := B.pool m ∩ B.hit f b
  have sub : B.hit f b ⊆ U ∪ B.pool o := by
    intro i hi
    obtain ⟨j,r,_,a⟩ := (B.mem_hit f (x := i) (b := b)).mp hi
    rcases B.sides_of f low fl r a with l|l
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨B.mem_pool.mpr l,hi⟩)
    · exact Finset.mem_union_right _ (B.mem_pool.mpr l)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have total := B.account f (show b ≤ 20 by unfold Flank at fl; omega)
  have e : (B.pool m \ B.hit f b).card + U.card = (B.pool m).card :=
    Finset.card_sdiff_add_card_inter _ _
  rw [B.pool_size hm,em] at e
  rw [B.hit_size f,B.pool_size ho,eo] at h
  omega

theorem paired_full {a : ℕ} (ne : b ≠ a) (h : x ∈ B.hit f b) (k : x ∈ B.hit f a) :
    f.Full x := by
  obtain ⟨p,r,_,u⟩ := (B.mem_hit f (x := x) (b := b)).mp h
  obtain ⟨q,t,_,v⟩ := (B.mem_hit f (x := x) (b := a)).mp k
  have diff : p.val ≠ q.val := by
    intro eq
    have := congrArg B.lineNo (show p = q from Subtype.ext eq)
    omega
  have big : 1 < (f.mates x.val).card := Finset.one_lt_card.mpr
    ⟨p.val,u.symm,q.val,v.symm,diff⟩
  have := f.degree_le B.schedule.tape.capped x.property
  unfold Fold.Full
  omega

end SquareHP.Rails.Size.Program
