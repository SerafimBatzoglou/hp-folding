module

public import SquareFold.MixedStrip

/-! Take k consecutive centers immediately available after i,
and match them backwards against the partners ending at j. -/
@[expose] public section
namespace SquareFold.Mixed.Rows
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ}
  {f : ℕ → Bool} {a n i j k l r s : ℕ} (p : Rows b S a n x v f)
include p

theorem even (i : ℕ) : (v i-v 0)%2 = 0 := by
  have := p.parity 0 i
  have := p.parity 0 0
  omega

theorem ahead (e : i ≤ j) : v i + margin (f i) ≤ v j + margin (f j) := by
  rcases e.lt_or_eq with h|rfl
  · have := p.partners.gap h
    have := margins (f i)
    have := margins (f j)
    omega
  exact le_rfl

theorem prepend_left (_il : i < l) (lr : l ≤ r) (rj : r ≤ j) (span : j ≤ i+n)
    (len : j+1 = r+k) (space : p.Y i + k ≤ p.X l)
    (next : Strip b S v f false l r s) :
    Strip b S v f true i j (k+s) := by
  let u := fun t : ℕ => (⟨true, x (p.Y i+t), v (j-t), f (j-t)⟩ : Pair)
  have pos : 0 < k := by omega
  have fit (t : ℕ) (h : t < k) :
      v i + margin (f i) ≤ x (p.Y i+t) ∧ x (p.Y i+t) + 4 ≤ v l ∧
      v r ≤ v (j-t) ∧ v (j-t)+margin (f (j-t)) ≤ v i+margin (f i)+b.n := by
    exact ⟨p.y_le.mp (by omega),p.x_lt.mp (by omega),p.partners.increasing.monotone (by omega),
      (p.room (i := i) (j := j-t) (by omega)).2⟩
  refine next.prepend (d := true) u pos ?_ ?_ ?_ ?_
  · intro t h
    have := fit t h
    have := p.partners.increasing.monotone lr
    have := p.parity (p.Y i+t) (j-t)
    refine ⟨⟨p.left _,p.right _,?_,?_⟩,p.mark _⟩
    · simp only [u,Gap,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
      omega
    change v (j-t) + (if true && f (j-t) then 2 else 4) ≤ x (p.Y i+t) + b.n
    rw [Bool.true_and]
    change v (j-t)+margin (f (j-t)) ≤ _
    omega
  · intro t h lt hk
    have := p.centers.gap (Nat.add_lt_add_left lt (p.Y i))
    have := p.partners.gap (show j-h < j-t by omega)
    have := p.parity (p.Y i+t) 0
    have := p.parity (p.Y i+h) 0
    have := p.even (j-t)
    have := p.even (j-h)
    simp only [u,Pair.Before,Gap,Bool.not_true,Bool.false_and,Bool.and_false,
      Bool.false_eq_true,ite_false]
    omega
  · have := fit 0 pos
    simp only [u,Edge,ite_true,Nat.sub_zero,Nat.add_zero] at *
    exact ⟨trivial,p.parity _ _,p.even _,this.1,le_rfl⟩
  intro t h m e
  obtain ⟨d,ev,ew,hi⟩ := e
  have := fit t h
  have := p.even (j-t)
  have := p.parity (p.Y i+t) 0
  simp only [u,Pair.Before,Gap,d,Bool.not_false,Bool.not_true,Bool.false_and,Bool.and_false,
    Bool.false_eq_true,ite_false] at hi ⊢
  omega

end SquareFold.Mixed.Rows
