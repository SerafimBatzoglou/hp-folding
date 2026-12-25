module
public import TriAPX.TraceFlip

/-! Transfer all outer strips and every retained insert to the joint
clock. A discarded interval has no geometric trace requirements. -/
@[expose] public section
namespace TriAPX.Triples.Inlay
open Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def kept (F : Finset β) : Finset (Key α β γ) :=
  ((F ×ˢ (univ : Finset γ)).image Sum.inr)ᶜ

theorem omitted (F : Finset β) :
    (kept (α := α) (γ := γ) F)ᶜ.card = F.card*Fintype.card γ := by
  rw [kept,compl_compl,card_image_of_injective _ Sum.inr_injective,card_product,card_univ]

theorem kept_inner (F : Finset β) (b : β) (c : γ) :
    (.inr (b,c) : Key α β γ) ∈ kept F ↔ b ∉ F := by
  simp [kept]

variable (L : Inlay α β γ) (P : Route) (F : Finset β)

structure Scene where
  outer : L.outer.Traces P univ
  part : β → Route
  inner : ∀ b, (L.localText b).Traces (part b) univ
  matchAt : ∀ b, b ∉ F → ∀ t, 0 ≤ t → t ≤ (part b).len →
    P.atTime ((L.start b : ℤ)+t) = (part b).atTime t

namespace Scene
variable {L P F} (A : L.Scene P F)

def place : Key α β γ → Site → Site
  | .inl a => A.outer.place a
  | .inr (b,c) => (A.inner b).place c

def rev : Key α β γ → Bool → Bool
  | .inl a => A.outer.rev a
  | .inr (b,c) => (A.inner b).rev c

omit [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem inner_trace (b : β) (c : γ) (h : b ∉ F) (t : Bool) (i : ℤ)
    (l : 0 ≤ i) (r : i ≤ Strip.steps (L.host.tag (.inr (b,c),t))) :
    P.atTime ((L.host.pos (.inr (b,c),t) : ℤ)-1+i) =
    A.place (.inr (b,c)) (Strip.walk (L.host.tag (.inr (b,c),t)) t (A.rev (.inr (b,c)) t) i) := by
  have j : L.host.tag (.inr (b,c),t) = (L.localText b).tag (c,t) :=
    ((L.part b).facing_tag _ _).symm
  have s : (L.host.pos (.inr (b,c),t) : ℤ) =
      (L.start b : ℤ)+(L.localText b).pos (c,t) := Int.natCast_add ..
  rw [j] at r ⊢
  have u := (A.inner b).first c (mem_univ _) t
  have v := (A.inner b).last c (mem_univ _) t
  have := (A.inner b).length
  have d := (A.inner b).trace c (mem_univ _) t i l r
  unfold Strip.steps at r
  rw [s,add_sub_assoc,add_assoc,A.matchAt b h _ (by omega) (by omega)]
  exact d

def traces : L.host.Traces P (kept F) where
  length := A.outer.length
  place := A.place
  unique := by
    rintro (a|⟨b,c⟩) _
    · exact A.outer.unique a (mem_univ _)
    exact (A.inner b).unique c (mem_univ _)
  step := by
    rintro (a|⟨b,c⟩) _
    · exact A.outer.step a (mem_univ _)
    exact (A.inner b).step c (mem_univ _)
  rev := A.rev
  first := by
    rintro (a|⟨b,c⟩) _ t
    · exact A.outer.first a (mem_univ _) t
    exact le_trans (by omega) (L.interval b (c,t)).1
  last := by
    rintro (a|⟨b,c⟩) _ t
    · exact A.outer.last a (mem_univ _) t
    have := L.interval b (c,t)
    have := L.fits b
    change L.pos (inside b (c,t)) + 4*L.tag (inside b (c,t)) + 7 ≤ L.outer.s
    omega
  trace := by
    rintro (a|⟨b,c⟩) h t i l r
    · exact A.outer.trace a (mem_univ _) t i l r
    exact A.inner_trace b c ((kept_inner F b c).mp h) t i l r

end Scene
end TriAPX.Triples.Inlay
