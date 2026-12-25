module

public import CubicHP.BoxCount

/-! Delete a child exactly when another, different symbol-port key
    gives the same output within the parent distance threshold. -/
@[expose] public section
namespace CubicHP.Code
variable {P α β : Type} [DecidableEq α] [DecidableEq β]
  {s : Finset P} {z : P → Site} {u : P → α} {q S Δ D bound : ℕ}
  {γ : α × Fin q → β}

def flagged (s : Finset P) (z : P → Site) (S : ℕ) (u : P → α) (γ : α × Fin q → β) :=
  (s ×ˢ (Finset.univ : Finset (Fin q))).filter fun x =>
    ∃ y ∈ s ×ˢ (Finset.univ : Finset (Fin q)), z y.1 ∈ box S (z x.1) ∧
      key u y ≠ key u x ∧ γ (key u y) = γ (key u x)

theorem flagged_parent {x : P × Fin q} (h : x ∈ flagged s z S u γ) : x.1 ∈ s :=
  (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1

theorem flag_sub (y : Site) :
    localList (flagged s z S u γ) (z ∘ Prod.fst) S y ⊆
      localList s z (2*S) y ×ˢ (Finset.univ : Finset (Fin q)) := by
  intro x hx
  obtain ⟨mem,c⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
    ⟨flagged_parent mem,box_mono c (by omega)⟩,Finset.mem_univ _⟩

theorem flag_local (y : Site) (x : P × Fin q)
    (hx : x ∈ localList (flagged s z S u γ) (z ∘ Prod.fst) S y) :
    key u x ∈ duplicates ((localList s z (2*S) y).image u ×ˢ Finset.univ) γ := by
  obtain ⟨bad,close⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,v,hv,near,ne,eq⟩ := Finset.mem_filter.mp bad
  have loc := (Finset.mem_product.mp (flag_sub y hx)).1
  have loc' : v.1 ∈ localList s z (2*S) y := Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp hv).1,box_mono (box_add close near) (by omega)⟩
  exact duplicate_of_eq (b := key u v)
    (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem u loc,Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem u loc',Finset.mem_univ _⟩)
    ne.symm eq.symm

theorem flagged_bound (expand : Expands γ bound D) (lim : Limited s z 2)
    (size : 2*(2*(2*S)+1)^3 ≤ bound)
    (mult : ∀ y, Limited (localList s z (2*S) y) u Δ) :
    D * (flagged s z S u γ).card ≤ 16*Δ*s.card*q := by
  have localBound (y : Site) :
      D * (localList (flagged s z S u γ) (z ∘ Prod.fst) S y).card ≤
        (2*Δ*q) * (localList s z (2*S) y).card := by
    have h := expand.lift ((lim.local_card (2*S) y).trans size)
      (mult y) (flag_sub y) (flag_local y)
    rwa [Nat.mul_right_comm (2*Δ)] at h
  have c := double_count (flagged s z S u γ) Prod.fst (fun _ h => flagged_parent h)
    D (2*Δ*q) localBound
  refine c.trans (le_of_eq ?_)
  rw [show 16 = 8*2 by rfl]
  ac_rfl

end CubicHP.Code
