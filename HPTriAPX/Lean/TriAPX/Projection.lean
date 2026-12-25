module
public import TriAPX.Three

/-! Sum the projection losses over the six bracketed sides by charging
each connecting arc to the single axial form it shares with both sides.
No assumptions about the positions of actual extrema are needed. -/
@[expose] public section
namespace TriAPX.Projection
open Finset

/-- On each side, the two shared coordinates sum to twice the projection
and their difference is the outward support coordinate. -/
def twice (u : Ray → Site) (i : Ray) (z : Site) :=
  proj (u (before i)) z + proj (u i) z

def outer (u : Ray → Site) (i : Ray) (z : Site) :=
  proj (u (before i)) z - proj (u i) z

def bill (u a b : Ray → Site) (i : Ray) :=
  twice u i (b i-a i) + 2*proj (u i) (a (i+1)-b i)

theorem telescope (u a b : Ray → Site) :
    ∑ i, bill u a b i = ∑ i, (outer u i (a i)+outer u i (b i)) := by
  let f (i : Ray) := 2*proj (u (before i)) (a i)
  have inj : Function.Injective (fun i : Ray => i+1) := by
    have t : ∀ i j : Ray, i+1 = j+1 → i = j := by decide +kernel
    exact fun _ _ => t _ _
  have shift : (∑ i : Ray, f (i+1)) = ∑ i : Ray, f i :=
    (Equiv.ofBijective _ inj.bijective_of_finite).sum_comp f
  have eq (i) : bill u a b i =
      (outer u i (a i)+outer u i (b i)) + (f (i+1)-f i) := by
    have t : ∀ j : Ray, before (j+1) = j := by decide +kernel
    simp only [bill,twice,outer,proj_sub,f,t]
    omega
  simp only [eq,sum_add_distrib,sum_sub_distrib,shift,sub_self,add_zero]

def drop (u : Ray → Site) (Y : Ray → ℤ) (i : Ray) (z : Site) := Y i - outer u i z

theorem budget (u a b : Ray → Site) (A B Y loss : Ray → ℤ)
    (arc : ∀ i, loss i ≤ 2*A i - twice u i (b i-a i))
    (join : ∀ i, proj (u i) (a (i+1)-b i) ≤ B i) :
    ∑ i, loss i ≤ 2*((∑ i, (A i+B i)) - ∑ i, Y i) +
      ∑ i, (drop u Y i (a i)+drop u Y i (b i)) := by
  have pay : ∑ i, (loss i + bill u a b i) ≤ ∑ i, 2*(A i+B i) := by
    apply sum_le_sum
    intro i _
    have := arc i
    have := join i
    unfold bill
    omega
  rw [sum_add_distrib,telescope,←mul_sum] at pay
  simp only [drop,sum_add_distrib,sum_sub_distrib] at pay ⊢
  omega

end TriAPX.Projection
