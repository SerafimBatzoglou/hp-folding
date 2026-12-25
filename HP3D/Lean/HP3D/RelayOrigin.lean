module

public import HP3D.RelayTable

/-! Every used token has an original issuer, with its final position determined solely by that issuer and the token. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

abbrev Schedule := ℕ → ℕ → Role
def update (r : Schedule) (b : Chart) : Chart := fun k => act (r k) (b k)
def pool (r : Schedule) (b : Chart) (k i : ℕ) :=
  (b k i).stock ++ (r k i).extension

structure Linked (s : Slide) (r : Schedule) : Prop where
  partner : ∀ k i, r k i ≠ .keep → ∃ l ≤ s.last, ∃ j ≤ s.size l,
    color k = color l ∧ pathAt s l j = pathAt s k i + (r k i).origin ∧
      r l j ∈ (r k i).donor

variable {s : Slide} {a : Gaps} {n k l i j : ℕ} {r : Schedule} {b : Chart}

def Issued (s : Slide) (r : Schedule) (b : Chart) (k i : ℕ) (t : Token) :=
  ∃ l ≤ s.last, ∃ j ≤ s.size l, color k = color l ∧
    ∃ u ∈ pool r b l j, offset (pathAt s l j) u = t ∧
      pathAt s l j + (r l j).move u = pathAt s k i

variable (m : ∀ k ≤ s.last, Matches (s.localData a n k) (r k) (b k))
include m

theorem issue {t : Token} {d : Pos} (g : l ≤ s.last) (v : j ≤ s.size l)
    (c : color k = color l) (p : pathAt s l j = pathAt s k i+d)
    (w : r l j ≠ .keep) (u : Role.supplies (r l j) d t) :
    Issued s r b k i (offset (pathAt s k i) t) := by
  obtain ⟨z,h,rfl,e⟩ := u
  refine ⟨l,g,j,v,c,z,?_,?_,?_⟩
  · rwa [pool,((m l g).typed _ w).2]
  · simp only [offset,p,add_assoc]
  rw [p,add_assoc,e,add_zero]

theorem origin (h : Linked s r) (hk : k ≤ s.last) (d : i ≤ s.size k) {t : Token}
    (e : (update r b k i).has (pathAt s k i) t) : Issued s r b k i t := by
  obtain ⟨u,f,rfl⟩ := e
  unfold update act Role.edit at f
  split at f
  next g =>
    exact ⟨k,hk,i,d,rfl,u,List.mem_append_left _ f,rfl,by simp [g,Role.move]⟩
  next g =>
    obtain ⟨l,v,j,x,c,p,w⟩ := h.partner k i g
    rcases Role.table (r k i) _ w u f with q|q
    · exact issue m hk d rfl (add_zero _).symm g q
    have z : r l j ≠ .keep := by
      intro a
      rw [a] at w
      cases eq : r k i <;> simp [eq,Role.donor] at w
    exact issue m v x c p z q

end Relay
end
end HP3D.Lower.Patch
