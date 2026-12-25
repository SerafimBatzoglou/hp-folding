module

public import HP3D.SkewSight

/-! Count two distinct transverse edges at each interior upper position. Independent shifts across rows yield the quadratic refund. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def interior (W s : ℕ) := (W-s-4)/2
def source (s : ℕ) (L : ℤ) (i : ℕ) := 2*((L+s)/2+i)+1
def edge (z L : ℤ) (s : ℕ) (a : ℕ × Bool) : Bond :=
  (site (foot z (source s L a.1) 1), site (foot (z+2) (source s L a.1+offset a.2) 1))

theorem unique (z L : ℤ) (s : ℕ) : Function.Injective (edge z L s) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ g
  have x := (inject (congrArg Prod.fst g)).1
  have y := (inject (congrArg Prod.snd g)).1
  cases a <;> cases b <;> simp [source,offset] at x y ⊢ <;> omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s W : ℕ} [NeZero s] {i j : ι}
  {p δ : ℝ} {l r : List Bool}

theorem across (g : Frequent p δ s l) (h : Frequent p δ s r)
    (q : W ≤ l.length) (v : W ≤ r.length)
    (u : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) (e : j ≠ i) (z L : ℤ) :
    2*(interior W s:ℝ)*(p^2-2*δ) ≤
      expect (fun a : ι → Fin s => (links (shifted l z L i a) (shifted r (z+2) L j a):ℝ)) := by
  let I := range (interior W s) ×ˢ (univ : Finset Bool)
  have t : (∑ _x ∈ I, (p*p-2*δ)) = 2*(interior W s:ℝ)*(p^2-2*δ) := by
    simp [I]
    ring
  rw [← t]
  apply Depth.pay_links _ _ (edge z L s) _ (unique ..).injOn
  rintro ⟨k,b⟩ a
  have lo : k < (W-s-4)/2 := mem_range.mp (mem_product.mp a).1
  let X := source s L k
  have m : (s:ℤ) ≤ X-L ∧ X-L+3 ≤ W ∧ X%2=1 := by unfold X source; omega
  have w : 1 ≤ offset b ∧ offset b ≤ 3 := by cases b <;> decide
  have c := visible g i (X:=X-L) (by omega) (by omega) z L
  have y := visible h j (X:=X+offset b-L) (by omega) (by omega) (z+2) L
  rw [show L+(X-L)=X by omega] at c
  rw [show L+(X+offset b-L)=X+offset b by omega] at y
  exact c.cross y d u u e (crossing z X 1 m.2.2 b)

end

end HP3D.Profile.Runs.Skew
