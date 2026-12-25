module

public import FccHP.StripePoint

/-! Sum the degrees on an interior visit. The total lower bound
depends only on its H count. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {l a r y z x : ℤ}

def stripe (l r y z : ℤ) := (Finset.Icc l r).image (fun x => cart (x,y,z))

theorem stripe_inj (y z : ℤ) : Function.Injective (fun x => cart (x,y,z)) :=
  fun _ _ e => congrArg Prod.fst (cart_inj e)

theorem stripe_card (l r y z : ℤ) :
    (stripe l r y z).card = (Finset.Icc l r).card :=
  Finset.card_image_of_injective _ (stripe_inj _ _)

theorem Full.sub (ok : Full f l a r y z) : stripe l r y z ⊆ f.black := by
  intro p m
  obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  exact ok.same i _ lo hi (by omega) (by omega)

theorem target_sum (le : l+3 ≤ a) (ge : a+3 ≤ r) :
    ∑ x ∈ Finset.Icc l r, target l a r x = 9*(Finset.Icc l r).card + 3 := by
  let I := Finset.Icc l r
  have atPt (x : ℤ) (_ : x ∈ I) :
      target l a r x + (if x=l then 2 else 0) + (if x=r then 2 else 0) =
        9 + (if x=a-1 then 2 else 0) + (if x=a then 3 else 0) +
          (if x=a+1 then 2 else 0) := by
    unfold target; split_ifs <;> omega
  have eq := Finset.sum_congr rfl atPt
  have ml : l ∈ I := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have mr : r ∈ I := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have ma : a ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have mb : a-1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have mc : a+1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',ml,mr,ma,mb,mc,ite_true,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  change ∑ x ∈ I, target l a r x = 9*I.card + 3
  omega

theorem Full.total (ok : Full f l a r y z) :
    9*(stripe l r y z).card + 3 ≤ ∑ u ∈ stripe l r y z, f.degree u := by
  rw [stripe_card,← target_sum ok.before ok.after,stripe,Finset.sum_image (stripe_inj _ _).injOn]
  exact Finset.sum_le_sum (fun _ h => ok.point (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2)

end FccHP.Stack
