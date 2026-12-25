module

public import HP3D.RelayChains

/-! Union of locally certified relay chains. Only selected heads split a pair. The same ordinary donors can be certified many times. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

def collect (s : Slide) (b : Chart) (m : Ink) (f : Select) : Schedule :=
  fun k i => if ∃ w, Active s b m f k i w then
    decideRole (b k i) (m (color k)) (pathAt s k i) else .keep

variable {s : Slide} {b : Chart} {m : Ink} {f : Select} {k i : ℕ} {w : Role}

theorem Active.selected (q : Active s b m f k i w) : collect s b m f k i = w := by
  rw [collect,ite_eq_left (show ∃ u, Active s b m f k i u from ⟨w,q⟩)]
  exact q.permit.order

theorem active_of (h : collect s b m f k i ≠ .keep) :
    Active s b m f k i (collect s b m f k i) := by
  by_cases d : ∃ w, Active s b m f k i w
  · obtain ⟨w,q⟩ := d
    rwa [q.selected]
  exact (h (ite_eq_right d)).elim

theorem authorized : Permitted s b m (collect s b m f) :=
  fun _ _ e => (active_of e).permit

theorem starts (g : ∀ k i, f k i → Begin s b m k i) :
    (collect s b m f k i).first ↔ f k i := by
  refine ⟨fun e => ((active_of (Role.change_first e)).head e).1,fun e => ?_⟩
  obtain ⟨w,h⟩ := g k i e
  have a : Active s b m f k i w := .inr (.inl ⟨e,h⟩)
  rw [a.selected]
  exact h.first

theorem plans {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) (hk : k ≤ s.last) :
    Matches (s.localData a n k) (collect s b m f k) (b k) := by
  refine ⟨?_,?_,?_⟩
  · intro i d
    have v := (active_of d).permit
    exact ⟨by rw [s.local_len h hk]; exact v.step,v.prior⟩
  · intro i d
    obtain ⟨g,t⟩ := (active_of (Role.change_first d)).head d
    obtain ⟨u,e,r⟩ := t.next
    have q : Active s b m f k (i+1) u := .inr (.inr ⟨i,_,rfl,g,t,e,r⟩)
    rw [q.selected]
    exact e
  intro i d
  obtain ⟨j,u,l,g,t,e⟩ := (active_of (Role.change_second d)).tail d
  have q : Active s b m f k j u := .inr (.inl ⟨g,t⟩)
  exact ⟨j,l,by rw [q.selected]; exact e⟩

def LinkedAt (s : Slide) (r : Schedule) (k i : ℕ) (w : Role) :=
  ∃ l ≤ s.last, ∃ j ≤ s.size l, color k = color l ∧ pathAt s l j = pathAt s k i + w.origin ∧
    r l j ∈ w.donor

theorem Chain.link (q : Chain s b m k i w) (d : collect s b m f k i = w) :
    LinkedAt s (collect s b m f) k i w := by
  cases q with
  | start a =>
    exact ⟨k,a.row,i,a.step.le,rfl,by simp [Role.origin],by simp [d,Role.donor]⟩
  | @step k i w l j u _ v c e t g =>
    have a : Active s b m f l j u := .inl ⟨g,v⟩
    exact ⟨l,v.permit.row,j,v.permit.step.le,c,e,by rwa [a.selected]⟩

theorem Active.link (q : Active s b m f k i w) : LinkedAt s (collect s b m f) k i w := by
  have d := q.selected
  rcases q with ⟨_,a⟩|⟨_,a⟩|⟨j,u,rfl,g,h,t,_⟩
  · exact a.link d
  · exact a.routed.link d
  have a : Active s b m f k j u := .inr (.inl ⟨g,h⟩)
  refine ⟨k,a.permit.row,j,a.permit.step.le,rfl,?_,?_⟩
  · rcases Role.pair_second t with rfl|rfl <;> exact minus_step ..
  rw [a.selected]
  rcases t with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Role.donor]

theorem valid {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) (v : Legal s a n b) :
    Valid s a n (collect s b m f) b :=
  ⟨v,fun _ t => plans h t,⟨fun _ _ d => (active_of d).link⟩,supplied v authorized.space,
    fun _ _ e => (active_of (Role.change_first e)).permit.band e⟩

end Relay
end
end HP3D.Lower.Patch
