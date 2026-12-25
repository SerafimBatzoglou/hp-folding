module
public import TriAPX.Visits

/-! Derive every H coverage and separation requirement of the score
calculation from actual placements of the socket-to-socket subwords. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α : Type} [Fintype α]

theorem socket_unique (B : Triples α) {a b : α} {i k : ℤ}
    {u : 0 ≤ i} {v : i ≤ Strip.steps (B.tag a)} {x : 0 ≤ k} {y : k ≤ Strip.steps (B.tag b)}
    (e : B.socket a i u v = B.socket b k x y) : a = b := by
  have eq := congrArg Fin.val e
  change B.offset a+i.toNat = B.offset b+k.toNat at eq
  have := B.offset_eq a
  have := B.offset_eq b
  unfold Strip.steps at v y
  by_contra ne
  have := B.apart a b ne
  omega

structure Visits (B : Triples (α × Bool)) (f : Fold B.word) (S : Finset α) where
  place : α → Site → Site
  unique : ∀ a ∈ S, Function.Injective (place a)
  step : ∀ a ∈ S, ∀ x y, Adj x y → Adj (place a x) (place a y)
  rev : α → Bool → Bool
  trace : ∀ a ∈ S, ∀ t i, ∀ u : 0 ≤ i, ∀ v : i ≤ Strip.steps (B.tag (a,t)),
    f.pos (B.socket (a,t) i u v) = place a (Strip.walk (B.tag (a,t)) t (rev a t) i)

variable {B : Triples (α × Bool)} {f : Fold B.word} {S : Finset α}

omit [Fintype α] in
theorem Paired.tag (h : B.Paired) (a : α) (t : Bool) : B.tag (a,t) = B.pairLabel a := by
  cases t
  · rfl
  exact h a

namespace Visits
variable (H : B.Visits f S) (h : B.Paired)

include h in
theorem at_site (a : α) (ha : a ∈ S) (z : Site) (hz : Strip.onRows (B.pairLabel a) z) :
    ∃ t i, ∃ l : 0 ≤ i, ∃ u : i ≤ Strip.steps (B.tag (a,t)),
      B.socket (a,t) i l u ∈ hs B.word ∧ f.pos (B.socket (a,t) i l u) = H.place a z := by
  obtain ⟨t,i,l,r,m,eq⟩ := Strip.cover _ (H.rev a) z hz
  rw [← h.tag a t] at r m eq
  exact ⟨t,i,l,r,(B.socket_h _ i l r).mpr m,(H.trace a ha t i l r).trans (congrArg _ eq)⟩

def strips : Strips f B.pairLabel S where
  place := H.place
  unique := H.unique
  step := H.step
  filled a ha z hz := by
    obtain ⟨_,_,_,_,m,eq⟩ := H.at_site h a ha z hz
    exact mem_image.mpr ⟨_,m,eq⟩
  separate a ha b hb ne x y hx hy := by
    obtain ⟨_,_,_,_,_,e⟩ := H.at_site h a ha x hx
    obtain ⟨_,_,_,_,_,g⟩ := H.at_site h b hb y hy
    intro eq
    exact ne (congrArg Prod.fst (B.socket_unique (f.avoid (e.trans (eq.trans g.symm)))))

include H h in
theorem score [DecidableEq α] {b u : ℕ} (tags : ∀ x, B.tag x ≤ b) (few : Sᶜ.card ≤ 4*u) :
    ceiling B.word ≤ f.score + releaseRate b*u :=
  B.released h tags (H.strips h) few

end Visits
end TriAPX.Triples
