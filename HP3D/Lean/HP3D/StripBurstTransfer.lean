module

public import HP3D.StripBurstRate

/-! Soundness of a packed bid from one eligible deposit and the common check for two child records. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

namespace Bid

def one (p : Bool) (k n v : ℕ) (r d : ℤ) : Bid := ⟨point n p k r,reward v r d⟩

variable {t : Bool → List Shape} {s : Shape} {p x y z : Bool} {k v : ℕ}
  {r : ℤ} {h u : Flags}

theorem deposit (a : Book t) (f : (t p)[k]?=some s) (g : Rate t s p x v)
    (l : Range r) (w : ∃ b, h=b++u) (m : s.fits u) (y z : Bool) :
    Backed t h x y z (one p k s.n v r (bill10 x y z)) := by
  obtain ⟨lo,hi⟩ := bill_bounds x y z
  refine ⟨g.bounded l lo,?_⟩
  rintro q j d b ⟨_,hj,c⟩ e
  change Claims (digit 20 (reward v r (bill10 x y z)) (slot 0 q j)) 0 d at c
  rw [start,reward_eq g.safe l lo (column q hj)] at c
  obtain ⟨rfl,o,C,P⟩ := permits_payment (g.agrees q j b hj e) l lo hi c
  have kn : k < 175 := by
    rw [← a.width (!q)]
    exact (List.getElem?_eq_some_iff.mp f).choose
  have un : u.length=s.n := by
    simp only [Shape.fits,Bool.and_eq_true,decide_eq_true_eq] at m
    exact m.1.1
  have sn : s.n<24 := by
    have t' := a.row f
    simp only [Shape.checked,decide_eq_true_eq] at t'
    omega
  refine ⟨u,k,r,s,f,w,m,?_,?_⟩
  · rw [un]
    exact pointed _ sn kn l
  simp only [Deposit.pays,decide_eq_true_eq]
  exact ⟨o,C,P⟩

def accepts (b : Bid) (d : ℤ) (v : ℕ) :=
  check 20 8400 b.seed && clean 20 8400 (pull d v) && b.meets v

def bids (t : Bool → List Shape) (h : Flags) (v : ℕ) := interpret t h (due v)

theorem transfer {b : Bid} {i j : ℕ} {l m : Flags}
    (a : Book t) (p : Backed t h x y z b) (f : Valid i) (g : Valid j)
    (s : ∃ c, h++[x]=c++l) (r : ∃ c, h++[x]=c++m)
    (c : b.accepts (bill10 x y z) (merge 20 8400 i j)) :
    let w := parent (bill10 x y z) b.seed (merge 20 8400 i j)
    Valid w ∧ Supplies x y z (bids t h w) (bids t l i) ∧
      Supplies x y z (bids t h w) (bids t m j) := by
  simp only [accepts,Bool.and_eq_true] at c
  obtain ⟨e,k,I,J⟩ := carry_both f g (checked c.1.1) c.1.2
  have d := both f g
  exact ⟨e,supplies a s I (meets_ok p (merged f g) c.2 d.1 k),
    supplies a r J (meets_ok p (merged f g) c.2 d.2 k)⟩

end Bid

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
