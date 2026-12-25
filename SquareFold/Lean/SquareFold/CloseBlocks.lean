module

public import SquareFold.CloseRing
public import SquareFold.ArcTransfer

/-! Use the two possible matchings between the two rows and
the intervening arcs. The outside arc is lifted through the cut. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A C : Finset ℤ} {top : ℕ}
  {a c d e u s t : ℤ}

theorem strict_two {B D : Finset ℤ} (h : Ahead 1 B D) : Ahead 2 B D := by
  intro x i y j
  have := h _ i _ j
  omega

namespace Frame

theorem left_row (p : Frame b U V u) (sub : A ⊆ U) : Row b true A :=
  ⟨fun _ i _ j => p.left _ (sub i) _ (sub j),fun _ i => p.center.2 _ (sub i)⟩

theorem right_row (p : Frame b U V u) (sub : A ⊆ V) : Row b false A :=
  ⟨fun _ i _ j => p.right _ (sub i) _ (sub j),fun _ i => p.partner.2 _ (sub i)⟩

theorem wrap (p : Frame b U V u) (lo : u ≤ a) (hi : e ≤ u+b.n)
    (left : A ⊆ U) (right : C ⊆ U)
    (after : ∀ x ∈ A, a+s ≤ x) (prior : ∀ x ∈ C, x+t ≤ e) :
    ∃ D, D.card = (outside V a e).card ∧ Row b false D ∧ Ahead t C D ∧ Ahead s D (shift b.n A) := by
  have sub : outside V a e ⊆ V := Finset.filter_subset _ _
  have h := p.right_row sub
  refine ⟨_,p.right.roll_card b.pos sub (a+1),⟨h.tight.rolled _ b.even,
    ((p.partner.restrict sub).rolled _).2⟩,?_,?_⟩
  · intro x i y j
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp j
    have := p.parity _ (right i) _ (sub m)
    have := prior _ i
    have := (Finset.mem_filter.mp m).2
    have := p.tokens _ (sub m)
    have := b.even
    unfold roll
    split <;> omega
  intro y j x i
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp i
  have := p.parity _ (left k) _ (sub m)
  have := after _ k
  have := p.tokens _ (sub m)
  have := b.even
  have := p.sites _ (left k)
  unfold roll
  split <;> omega

theorem close_pair (p : Frame b U V u) (z : Low b top)
    (hi : e ≤ u+b.n) (left : A ⊆ U) (right : C ⊆ U)
    (lo : u ≤ a) (ab : ∀ x ∈ A, a+s ≤ x ∧ x+s ≤ c)
    (cd : ∀ x ∈ C, d+t ≤ x ∧ x+t ≤ e)
    (order : (s = 4 ∧ t = 1) ∨ (s = 1 ∧ t = 4))
    (ha : A.Nonempty) (hb : (middle V c d).Nonempty)
    (hc : C.Nonempty) (hd : (outside V a e).Nonempty) :
    let B := middle V c d
    let D := outside V a e
    min A.card D.card + min B.card C.card ≤ top ∧
    min A.card B.card + min D.card C.card ≤ top := by
  have sub : middle V c d ⊆ V := Finset.filter_subset _ _
  obtain ⟨D,eq,r,k,l⟩ := p.wrap lo hi left right (fun _ i => (ab _ i).1) (fun _ i => (cd _ i).2)
  have f : Ahead s A (middle V c d) := by
    intro x i y j
    have := p.parity _ (left i) _ (sub j)
    have := ab _ i
    have := (Finset.mem_filter.mp j).2
    omega
  have g : Ahead t (middle V c d) C := by
    intro y j x i
    have := p.parity _ (right i) _ (sub j)
    have := cd _ i
    have := (Finset.mem_filter.mp j).2
    omega
  have nd : D.Nonempty := Finset.card_pos.mp (eq.symm ▸ Finset.card_pos.mpr hd)
  dsimp only
  rw [← eq]
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z.ring (p.left_row left) (p.right_row sub) (p.left_row right) r f (strict_two g) (strict_two k) l ha hb hc nd
  exact z.rotate (p.left_row left) (p.right_row sub) (p.left_row right) r (strict_two f) g k (strict_two l) ha hb hc nd

end Frame
end SquareFold.Swing.Arcs
