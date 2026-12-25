module

public import CubicHP.NearCollision

/-! A local invariant for good nodes. The tag contains the source
    vertex and the absolute address. Equal tags need not mean equal
    occurrences because a vertex may occur on several strands. -/
@[expose] public section
namespace CubicHP.Code
variable {P α β τ : Type} {s : Finset P} {z : P → Site} {u : P → α}
  {tag : P → τ} {S Δ R T q : ℕ}

def Separated (s : Finset P) (z : P → Site) (S : ℕ) (u : P → α) (tag : P → τ) :=
  ∀ x ∈ s, ∀ y ∈ s, z x ∈ box (4*S) (z y) → u x = u y → tag x = tag y

theorem Separated.limited [DecidableEq α] [DecidableEq τ]
    (h : Separated s z S u tag) (lim : Limited s tag Δ) (c : Site) :
    Limited (localList s z (2*S) c) u Δ := by
  intro a
  let fiber := (localList s z (2*S) c).filter fun p => u p = a
  by_cases e : fiber.Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨xm,xa⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs,xc⟩ := Finset.mem_filter.mp xm
    refine (Finset.card_le_card ?_).trans (lim (tag x))
    intro y hy
    obtain ⟨ym,ya⟩ := Finset.mem_filter.mp hy
    obtain ⟨ys,yc⟩ := Finset.mem_filter.mp ym
    exact Finset.mem_filter.mpr ⟨ys,h y ys x xs
      (box_mono (box_add (box_symm xc) yc) (by omega)) (ya.trans xa.symm)⟩
  · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp e)).le.trans
      (Nat.zero_le Δ)

variable [DecidableEq P] [DecidableEq α] [DecidableEq β]
  {γ : α × Fin q → β} {ref : P × Fin q → Site}

def kept (s : Finset P) (z : P → Site) (S : ℕ) (u : P → α) (γ : α × Fin q → β) :=
  (s ×ˢ Finset.univ) \ flagged s z S u γ

theorem Separated.step (h : Separated s z S u tag)
    (near : ∀ x ∈ s ×ˢ Finset.univ, ref x ∈ box R (z x.1)) (gap : 4*T+R+R ≤ S) :
    Separated (kept s z S u γ) ref T (γ ∘ key u) (key tag) := by
  intro x hx y hy close eq
  obtain ⟨xm,clean⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨ym,_⟩ := Finset.mem_sdiff.mp hy
  have d : z x.1 ∈ box S (z y.1) :=
    box_mono (box_add (box_add (near y ym) close) (box_symm (near x xm))) (by omega)
  have keys : key u x = key u y := by
    by_contra ne
    exact clean (Finset.mem_filter.mpr ⟨xm,y,ym,box_symm d,Ne.symm ne,eq.symm⟩)
  exact Prod.ext (h _ (Finset.mem_product.mp xm).1 _ (Finset.mem_product.mp ym).1
    (box_mono d (by omega)) (congrArg Prod.fst keys)) (congrArg (fun v : α × Fin q => v.2) keys)

end CubicHP.Code
