module

public import SquareFold.MixedPlace

/-! Move a marked gap to the origin. If two groups land in
the same gap, use the union of their assigned ranks. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Swing
open Sites (Board)
variable {w : Word} {b : Board w} {S U G H : Finset ℤ} {x v : ℕ → ℤ}
    {f : ℕ → Bool} {X Y : ℕ → ℕ} {a n i j k L : ℕ} {P W : ℤ}

def peak (X Y : ℕ → ℕ) (i : ℕ) := X (i+1) - Y i

theorem Placement.card (h : Placement U G X Y j) (g : G ⊆ U) (p : Listing P U x) :
    G.card ≤ peak X Y j := by
  have sub : G.image (Arcs.count U) ⊆ (Finset.Ico (Y j) (X (j+1))).image (· % U.card) := by
    intro t m
    obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨r,u,v,w⟩ := h z e
    exact Finset.mem_image.mpr ⟨r,Finset.mem_Ico.mpr ⟨u,v⟩,w⟩
  have inj : Set.InjOn (Arcs.count U) G := by
    intro t e z l m
    exact (p.at_rank (g e)).symm.trans ((congrArg x m).trans (p.at_rank (g l)))
  have b := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injOn inj,Nat.card_Ico] at b

theorem Placement.union (h : Placement U G X Y j) (q : Placement U H X Y j) :
    Placement U (G ∪ H) X Y j := fun z m => (Finset.mem_union.mp m).elim (h z) (q z)

def Ceiling (n a k L : ℕ) :=
  ∀ {X Y}, Wheel X Y n a → NoRoutes X Y n k →
    peak X Y 0 ≤ L ∧ ∀ j, 0 < j → j < n → peak X Y 0 + peak X Y j ≤ L

namespace Rows
variable (p : Rows b S a n x v f)

include p in
theorem offset (h : ℕ) :
    Rows b S a n x (fun i => v (h+i)) (fun i => f (h+i)) where
  centers := p.centers
  partners := p.partners.offset h
  start := by
    have := p.partners.increasing.monotone (Nat.zero_le (h+0))
    have := p.start
    omega
  repeatFlag i := by rw [← add_assoc,p.repeatFlag]
  left := p.left
  right i := p.right _
  mark i := p.mark _
  parity i j := p.parity _ _

theorem two (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (cap : Ceiling n a k L) (hi : i < n) (hj : j < n) :
    peak p.X p.Y i ≤ L ∧ (i ≠ j → peak p.X p.Y i + peak p.X p.Y j ≤ L) := by
  have e (i : ℕ) := cap (p.offset i).wheel ((p.offset i).no_routes low len cost)
  have pair (i j : ℕ) (lt : i < j) (h : j < n) : peak p.X p.Y i + peak p.X p.Y j ≤ L := by
    have z := (e i).2 (j-i) (by omega) (by omega)
    change p.X (i+(0+1))-p.Y (i+0)+(p.X (i+(j-i+1))-p.Y (i+(j-i))) ≤ L at z
    rwa [← Nat.add_assoc i (j-i),Nat.add_sub_of_le lt.le] at z
  refine ⟨(e i).1,fun ne => ?_⟩
  rcases lt_or_gt_of_ne ne with r|r
  · exact pair i j r hj
  rw [add_comm]
  exact pair j i r hi

end Rows
end SquareFold.Mixed
