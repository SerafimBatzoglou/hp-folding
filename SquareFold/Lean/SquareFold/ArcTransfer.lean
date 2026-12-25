module

public import SquareFold.ArcIndices

/-! From the real center and midpoint positions to both systems of
prefix inequalities. A slot crossing the cut is counted in two pieces. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V A : Finset ℤ}
  {u a : ℤ} {n i j : ℕ} {v : ℕ → ℤ}

def turn (b : Board w) (U : Finset ℤ) (a : ℤ) := U.image (roll b.n a)

theorem Frame.rot (p : Frame b U V u) (lo : u ≤ a) (hi : a < u+b.n) :
    Frame b (turn b U a) (turn b V a) a := by
  refine ⟨p.left.rolled a b.even,p.right.rolled a b.even,p.center.rolled a,
    p.partner.rolled a,?_,?_,?_⟩
  · intro x i y j
    obtain ⟨s,l,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨t,r,rfl⟩ := Finset.mem_image.mp j
    have := p.parity _ l _ r
    have := b.even
    unfold roll
    split_ifs <;> omega
  · intro x i
    obtain ⟨s,l,rfl⟩ := Finset.mem_image.mp i
    have := p.sites s l
    unfold roll
    split <;> omega
  intro x i
  obtain ⟨s,l,rfl⟩ := Finset.mem_image.mp i
  have := p.tokens s l
  unfold roll
  split <;> omega

namespace Indexed

theorem windows {top : ℕ} (p : Indexed b U V u n v) (z : Limited b top)
    (size : top < n) : Windows (loadAt U v) n top := by
  refine ⟨p.mono,?_,?_⟩
  · intro i h
    have q := p.out (i := i) (j := i+(n-top)) (by omega) (by omega)
    have := p.toFrame.single z (p.lo (i := i) (by omega))
      (p.lt (j := i+(n-top)) (by omega) (by omega)) (p.hi (by omega)) (by omega)
    have := p.gap (i := i) (j := i+(n-top)) (by omega) (by omega)
    omega
  intro i m l t hm cap hl hi choice
  let j := i+m
  let k := i+m+l-1
  let r := i+(n-top)+l
  have ij : i < j := by unfold j; omega
  have jk : j ≤ k := by unfold j k; omega
  have kr : k < r := by unfold k r; omega
  have rn : r ≤ n := by unfold r; omega
  have a := p.mid jk (by omega)
  have c := p.out (i := i) (j := r) (by omega) rn
  have d := p.toFrame.two z (p.lo (by omega)) (p.lt ij (by omega))
    (p.le jk (by omega)) (p.lt kr rn) (p.hi rn)
    (l := l) (by unfold j k at *; omega) (by unfold r at *; omega) choice (by omega)
  have := p.gap ij.le (by omega)
  have := p.gap kr.le rn
  change loadAt U v j ≤ _ ∨ loadAt U v r ≤ loadAt U v k + _
  omega

theorem stops (p : Indexed b U V u 18 v) (z : Short b) (many : 34 ≤ U.card) :
    Stops (loadAt U v) := by
  have k := p.windows z (by decide)
  exact ⟨p.mono,by rw [p.zero,p.total]; omega,k.one,k.two⟩

theorem last_block {top : ℕ} (p : Indexed b U V u n v) (z : Limited b top) (pos : 0 < top) (many : (top+1) < n) :
    loadAt U v n + loadAt U v 1 ≤ loadAt U v (top+1) + loadAt U v 0 + (top+2) := by
  let a := v (top+1)
  let c := v 1
  have ca : c < a := p.lt (by omega) (by omega)
  have lo : u ≤ c := p.lo (by omega)
  have hi : a < u+b.n := (p.tokens _ (p.mem _ many)).2
  let R := p.toFrame.rot (lo.trans ca.le) hi
  have m : (top+1) ≤ (outside (turn b V a) a (c+b.n)).card := by
    have sub : middle V c a ⊆ V := Finset.filter_subset _ _
    have ct := p.mid (i := 1) (by omega : 1 ≤ (top+1)) many
    have s : turn b (middle V c a) a ⊆ outside (turn b V a) a (c+b.n) := by
      intro y q
      obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp q
      obtain ⟨l,h,k⟩ := Finset.mem_filter.mp i
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ l,?_⟩
      unfold roll
      split <;> omega
    have e := Finset.card_le_card s
    unfold turn at e ⊢
    rw [p.right.roll_card b.pos sub] at e
    change 1+(middle V c a).card = (top+1)+1 at ct
    omega
  have bound := R.single z le_rfl (by omega) (by omega) m
  have d : Disjoint (front U c) (back U a) := by
    rw [Finset.disjoint_left]
    intro x i j
    have := (Finset.mem_filter.mp i).2
    have := (Finset.mem_filter.mp j).2
    omega
  have sub : front U c ∪ back U a ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have s : turn b (front U c ∪ back U a) a ⊆ span (turn b U a) a (c+b.n) := by
    intro y q
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp q
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (sub i),?_⟩
    have := p.sites _ (sub i)
    simp only [front,back,Finset.mem_union,Finset.mem_filter] at i
    unfold roll
    split <;> omega
  have k := (Finset.card_le_card s).trans bound
  unfold turn at k
  rw [p.left.roll_card b.pos sub,Finset.card_union_of_disjoint d] at k
  have := split_card U a
  rw [p.total,p.zero]
  change U.card + (front U c).card ≤ (front U a).card + 0 + (top+2)
  omega

theorem first_slot {top : ℕ} (p : Indexed b U V u n v) (z : Limited b top) (pos : 0 < top) (many : (top+1) < n)
    (sub : A ⊆ U) (first : ∀ x ∈ A, v 0 < x ∧ x < v 1)
    (clear : Clear b.n A V) : FirstSlot (loadAt U v) n A.card top := by
  refine ⟨p.windows z (by omega),?_,?_,p.last_block z pos many,?_⟩
  · rw [p.zero,zero_add]
    exact Finset.card_le_card fun x i => Finset.mem_filter.mpr ⟨sub i,(first _ i).2⟩
  · have q := p.out (i := 0) (j := n-top) (by omega) (by omega)
    have := p.toFrame.single z (p.lo (i := 0) (by omega))
      (p.lt (j := n-top) (by omega) (by omega)) (p.hi (by omega)) (by omega)
    have := p.gap (i := 0) (j := n-top) (by omega) (by omega)
    omega
  intro l k lo hi choice big
  let r := l+(n-top)
  have lr : l < r := by unfold r; omega
  have rn : r ≤ n := by unfold r; omega
  have q := p.out (i := 0) (j := r) (by omega) rn
  have m := p.mid lo (by omega)
  have bound := p.toFrame.crossed z (p.lo (by omega)) (p.lt (i := 0) (j := 1) (by omega) (by omega))
    (p.le lo (by omega)) (p.lt lr rn) (p.hi rn) sub first
    (fun x i y j => clear x i y ((Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)) j))
    (l := l) (by omega) (by unfold r at *; omega) choice hi
  have := p.gap lr.le rn
  change loadAt U v r ≤ _
  omega

end Indexed
end SquareFold.Swing.Arcs
