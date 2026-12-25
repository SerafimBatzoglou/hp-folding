module

public import HP3D.RelayOrigin

/-! Exclusive original resource pools imply exclusive new jobs. Transverse transfers only move exterior sites. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

def owns (s : Slide) (r : Schedule) (b : Chart) (k i : ℕ) (t : Token) :=
  ∃ u ∈ pool r b k i, offset (pathAt s k i) u = t

structure Supplied (s : Slide) (r : Schedule) (b : Chart) : Prop where
  allowed : ∀ k ≤ s.last, ∀ i ≤ s.size k, ∀ t, owns s r b k i t → Allowed s k t
  unique : ∀ k ≤ s.last, ∀ l ≤ s.last, color k = color l →
    ∀ i ≤ s.size k, ∀ j ≤ s.size l, ∀ t, owns s r b k i t → owns s r b l j t →
      k = l ∧ i = j

variable {s : Slide} {a : Gaps} {n k l i j : ℕ} {r : Schedule} {b : Chart} {t : Token}

theorem central {u : Token} (g : u.2 = center) (w : Role) : (w.move u).2 = 0 := by
  cases w <;> simp [Role.move,g] <;> split <;> rfl

namespace Supplied
variable (h : Supplied s r b)
include h

theorem inside (v : Issued s r b k i t) : Allowed s k t := by
  obtain ⟨l,x,j,y,c,u,w,rfl,p⟩ := v
  have a := h.allowed l x j y _ ⟨u,w,rfl⟩
  by_cases g : u.2 = center
  · have d := congrArg Prod.snd p
    simp only [Prod.snd_add,level_at,central g,add_zero] at d
    obtain rfl := parallel_rows c d.symm
    exact a
  simp only [Allowed,offset,g,ite_false,c] at a ⊢
  exact a

theorem exclusive (c : color k = color l)
    (x : Issued s r b k i t) (y : Issued s r b l j t) : k = l ∧ i = j := by
  obtain ⟨m,h₁,g,u₁,c₁,p,v₁,e₁,f₁⟩ := x
  obtain ⟨o,h₂,d,u₂,c₂,q,v₂,e₂,f₂⟩ := y
  obtain ⟨rfl,rfl⟩ := h.unique m h₁ o h₂ (c₁.symm.trans (c.trans c₂))
    g u₁ d u₂ t ⟨p,v₁,e₁⟩ ⟨q,v₂,e₂⟩
  have a := e₁.trans e₂.symm
  obtain ⟨e,f⟩ := Prod.mk.inj a
  obtain rfl := Prod.ext (add_left_cancel e) f
  exact Swap.inject c (f₁.symm.trans f₂)

theorem legal (w : Legal s a n b)
    (m : ∀ k ≤ s.last, Matches (s.localData a n k) (r k) (b k))
    (d : Linked s r) : Legal s a n (update r b) := by
  refine ⟨fun k g => (m k g).plan (w.plans k g),
    fun _ g _ e _ p => h.inside (origin m d g e p),?_⟩
  intro k g l v c i x j y t p q
  exact h.exclusive c (origin m d g x p) (origin m d v y q)

end Supplied

end Relay
end
end HP3D.Lower.Patch
