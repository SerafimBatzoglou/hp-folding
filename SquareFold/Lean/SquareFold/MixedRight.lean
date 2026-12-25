module

public import SquareFold.MixedLeft

/-! Take the partners starting at i, matching against a block of
centers from the right. The margin belongs to the partner. -/
@[expose] public section
namespace SquareFold.Mixed.Rows
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ}
  {f : ℕ → Bool} {a n i j k l r s : ℕ} (p : Rows b S a n x v f)

theorem prepend_right (il : i ≤ l) (lr : l ≤ r) (_rj : r < j) (span : j ≤ i+n)
    (len : l+1 = i+k) (space : p.Y r + k ≤ p.X j)
    (next : Strip b S v f true l r s) :
    Strip b S v f false i j (k+s) := by
  let z := fun t : ℕ => p.Y r + (k-1-t)
  let u := fun t : ℕ => (⟨false, v (i+t), x (z t), f (i+t)⟩ : Pair)
  have pos : 0 < k := by omega
  have fit (t : ℕ) (h : t < k) :
      v i ≤ v (i+t) ∧ v (i+t)+margin (f (i+t)) ≤ v l+margin (f l) ∧
      v r + margin (f r) ≤ x (z t) ∧ x (z t)+4 ≤ v j := by
    exact ⟨p.partners.increasing.monotone (by omega),p.ahead (by omega),p.y_le.mp
      (by unfold z; omega),p.x_lt.mp (by unfold z; omega)⟩
  refine next.prepend (d := false) u pos ?_ ?_ ?_ ?_
  · intro t h
    have := fit t h
    have := p.ahead lr
    have := (p.room span).1
    have := p.parity (z t) (i+t)
    refine ⟨⟨p.right _,p.left _,?_,?_⟩,p.mark _⟩
    · simp only [u,Gap,Bool.not_false,Bool.true_and,Bool.and_true]
      change v (i+t)+margin (f (i+t)) ≤ _ ∧ _
      omega
    change x (z t) + 4 ≤ v (i+t)+b.n
    omega
  · intro t h lt hk
    have := p.partners.gap (Nat.add_lt_add_left lt i)
    have := p.centers.gap (show z h < z t by unfold z; omega)
    have := p.parity (z h) 0
    have := p.parity (z t) 0
    have := p.even (i+t)
    have := p.even (i+h)
    simp only [u,Pair.Before,Gap,Bool.not_false,Bool.not_true,Bool.false_and,
      Bool.and_false,Bool.false_eq_true,ite_false]
    omega
  · have := fit 0 pos
    simp only [u,Edge,Bool.false_eq_true,ite_false,Nat.add_zero] at *
    exact ⟨trivial,p.even _,p.parity _ _,le_rfl,this.2.2.2⟩
  intro t h m e
  obtain ⟨d,ev,ew,hi⟩ := e
  have := fit t h
  have := p.even (i+t)
  have := p.parity (z t) 0
  simp only [u,Pair.Before,Gap,d,Bool.not_false,Bool.not_true,Bool.true_and,
    Bool.and_true,ite_true] at hi ⊢
  change (v (i+t) + margin (f (i+t)) ≤ _ ∧ _) ∧ (m.y + margin m.single ≤ _ ∧ _)
  omega

end SquareFold.Mixed.Rows
