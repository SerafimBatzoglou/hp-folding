module

public import SquareFold.ArcBlocks
public import SquareFold.ArcCounts
public import SquareFold.ArcPeak

/-! Count midpoint arcs inclusively, center slots half-open.
Boundary n is the first midpoint lifted through one period. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V : Finset ℤ}
  {u a c : ℤ} {n i j : ℕ} {v : ℕ → ℤ}

def count (U : Finset ℤ) (x : ℤ) := (front U x).card
def loadAt (U : Finset ℤ) (v : ℕ → ℤ) (i : ℕ) := count U (v i)

theorem count_le (U : Finset ℤ) (e : a ≤ c) : count U a ≤ count U c :=
  Finset.card_le_card fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,((Finset.mem_filter.mp h).2).trans_le e⟩

theorem count_lt (m : a ∈ U) (e : a < c) : count U a < count U c := by
  have := span_count U e.le
  have := Finset.card_pos.mpr (show (span U a c).Nonempty from
    ⟨a,Finset.mem_filter.mpr ⟨m,le_rfl,e⟩⟩)
  unfold count
  omega

theorem count_mem (h : a ∈ U) : count U a ∈ Finset.range U.card := by
  apply Finset.mem_range.mpr
  have := Finset.card_pos.mpr (show (back U a).Nonempty from
    ⟨a,Finset.mem_filter.mpr ⟨h,lt_irrefl _⟩⟩)
  have := split_card U a
  unfold count
  omega

theorem count_surj (h : i < U.card) : ∃ a ∈ U, count U a = i := by
  have inj : Set.InjOn (count U) U := by
    intro x p y q eq
    rcases lt_trichotomy x y with a|a|a
    · exact ((count_lt p a).ne eq).elim
    · exact a
    exact ((count_lt q a).ne eq.symm).elim
  have full : U.image (count U) = Finset.range U.card :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ m => count_mem m)
      (by rw [Finset.card_image_of_injOn inj,Finset.card_range])
  exact Finset.mem_image.mp (show i ∈ U.image (count U) by rw [full]; exact Finset.mem_range.mpr h)

structure Indexed (b : Board w) (U V : Finset ℤ) (u : ℤ) (n : ℕ) (v : ℕ → ℤ)
    : Prop extends Frame b U V u where
  size : V.card = n
  start : v 0 = u
  last : v n = u+b.n
  mem : ∀ i, i < n → v i ∈ V
  rank : ∀ i, i ≤ n → count V (v i) = i

theorem Frame.index (p : Frame b U V u) (m : u ∈ V) (size : V.card = n) :
    ∃ v, Indexed b U V u n v := by
  have each (i : ℕ) : ∃ y, (i < n → y ∈ V ∧ count V y = i) ∧ (n ≤ i → y = u+b.n) := by
    by_cases h : i < n
    · obtain ⟨y,j,z⟩ := count_surj (U := V) (i := i) (by omega)
      exact ⟨y,fun _ => ⟨j,z⟩,fun a => (h.not_ge a).elim⟩
    exact ⟨_,fun a => (h a).elim,fun _ => rfl⟩
  choose v h using each
  refine ⟨v,p,size,?_,(h n).2 le_rfl,fun i hi => ((h i).1 hi).1,?_⟩
  · have := Finset.card_pos.mpr (show V.Nonempty from ⟨u,m⟩)
    obtain ⟨q,r⟩ := (h 0).1 (by omega)
    exact le_antisymm (le_of_not_gt fun e => by have := count_lt m e; omega) (p.tokens _ q).1
  intro i hi
  rcases hi.eq_or_lt with rfl|e
  · rw [(h i).2 le_rfl]
    have eq : front V (u+b.n) = V := Finset.filter_true_of_mem fun y m => (p.tokens y m).2
    rw [count,eq,size]
  exact ((h i).1 e).2

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem lt (h : i < j) (k : j ≤ n) : v i < v j := by
  by_contra! no
  have := count_le V no
  rw [p.rank _ k,p.rank _ (h.le.trans k)] at this
  omega

theorem le (h : i ≤ j) (k : j ≤ n) : v i ≤ v j := by
  rcases h.eq_or_lt with rfl|t
  · exact le_rfl
  exact (p.lt t k).le

theorem lo (h : i ≤ n) : u ≤ v i := p.start ▸ p.le (Nat.zero_le _) h

theorem hi (h : i ≤ n) : v i ≤ u+b.n := p.last ▸ p.le h le_rfl

theorem mono (i j : ℕ) (h : i ≤ j) (k : j ≤ n) : loadAt U v i ≤ loadAt U v j :=
  count_le _ (p.le h k)

theorem zero : loadAt U v 0 = 0 := by
  rw [loadAt,p.start,count,Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x h =>
    (Finset.mem_filter.mp h).2.not_ge (p.sites _ (Finset.mem_filter.mp h).1).1

theorem total : loadAt U v n = U.card := by
  have eq : front U (u+b.n) = U := Finset.filter_true_of_mem fun x m => (p.sites x m).2
  rw [loadAt,p.last,count,eq]

theorem gap (h : i ≤ j) (k : j ≤ n) :
    loadAt U v i + (span U (v i) (v j)).card = loadAt U v j :=
  span_count _ (p.le h k)

theorem mid (h : i ≤ j) (k : j < n) :
    i + (middle V (v i) (v j)).card = j+1 := by
  have dis : Disjoint (front V (v i)) (middle V (v i) (v j)) := by
    rw [Finset.disjoint_left]
    exact fun _ m r => (Finset.mem_filter.mp m).2.not_ge (Finset.mem_filter.mp r).2.1
  have eq : front V (v i) ∪ middle V (v i) (v j) = insert (v j) (front V (v j)) := by
    ext x
    have := p.le h k.le
    have : x = v j → x ∈ V := fun e => e ▸ p.mem j k
    simp only [front,middle,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
    by_cases m : x ∈ V
    · simp only [m,true_and]; omega
    simp only [m,false_and,or_false]
    tauto
  have z := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis,Finset.card_insert_of_notMem (by simp [front])] at z
  exact (by change count V (v i) + _ = count V (v j) + 1 at z
            rwa [p.rank _ (h.trans k.le),p.rank _ k.le] at z)

theorem out (h : i < j) (k : j ≤ n) :
    j + (outside V (v i) (v j)).card = n+i+1 := by
  have a := p.lt h k
  have prev : v i ∈ V := p.mem _ (by omega)
  have eq : outside V (v i) (v j) = insert (v i) (front V (v i)) ∪ back V (v j) := by
    ext x
    have : x = v i → x ∈ V := fun e => e ▸ prev
    simp only [front,back,outside,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
    by_cases m : x ∈ V
    · simp only [m,true_and]; omega
    simp only [m,false_and,or_false]
    tauto
  have dis : Disjoint (insert (v i) (front V (v i))) (back V (v j)) := by
    rw [Finset.disjoint_left]
    intro x l r
    have := (Finset.mem_filter.mp r).2
    rcases Finset.mem_insert.mp l with e|m
    · omega
    have := (Finset.mem_filter.mp m).2
    omega
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_insert_of_notMem (by simp [front])]
  have := split_card V (v j)
  have := p.size
  have e := p.rank i (by omega)
  have f := p.rank j k
  unfold count at e f
  omega

end Indexed
end SquareFold.Swing.Arcs
