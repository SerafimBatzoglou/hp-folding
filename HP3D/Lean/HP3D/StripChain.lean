module

public import HP3D.StripMove

/-! Assemble a chain of pairs. Preserve the first section's extra sites for the incoming join and leave just the last outgoing payment unsettled. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Move

def Valid (D : ℕ) (l : List Pair) :=
  (∀ p ∈ l, Legal D p) ∧ l.IsChain Follows

def book (l : List Pair) := l.map ticket

structure Assembled (D : ℕ) (l : List Pair) (p : Move) : Prop where
  start : p.x=0
  finish : p.y=0
  word : p.word = Ticket.read (book l)
  levels : p.n = Ticket.levels (book l)
  amount : p.amount = Ticket.income (book l)
  cost : p.k+134 ≤ D*l.length
  last : p.toll ≤ D

variable {l : List Pair} {q : Pair} {D : ℕ}

theorem single (h : Legal D q) : Assembled D [q] q.toMove := by
  obtain ⟨v,k⟩ := h
  refine ⟨q.left,q.right,?_,?_,?_,by simpa using k,?_⟩
  · simp [Ticket.read,book,ticket]
  · simp [Ticket.levels,book,ticket]
  · simp [Ticket.income,book,ticket]
  unfold amount at v
  omega

theorem add_head {p : Move} (h : Legal D q) (g : Assembled D l p)
    (e : Next q.toMove p) : Assembled D (q::l) (attach e) := by
  refine ⟨q.left,g.finish,?_,?_,?_,?_,g.last⟩
  · rw [word_attach,g.word]
    rfl
  · change q.n+p.n = _
    rw [g.levels]
    rfl
  · rw [amount_attach,g.amount]
    rfl
  change q.k+134+p.k+134 ≤ _
  rw [List.length_cons,Nat.mul_add,Nat.mul_one]
  have := g.cost
  have := h.2
  omega

theorem chain (h : Valid D (q::l)) :
    ∃ p, Assembled D (q::l) p ∧ p.x=q.x ∧ ∀ z, q.more z ⊆ p.more z := by
  induction l generalizing q with
  | nil => exact ⟨_,single (h.1 _ List.mem_cons_self),rfl,fun _ => Subset.refl _⟩
  | cons b l ih =>
    obtain ⟨v,g⟩ := h
    obtain ⟨y,k⟩ := List.isChain_cons_cons.mp g
    obtain ⟨p,a,x,m⟩ := ih (q:=b) ⟨(List.forall_mem_cons.mp v).2,k⟩
    have e : Next q.toMove p := by
      intro z
      rw [x]
      exact (y z).mono (Subset.refl _) (m _) le_rfl
    exact ⟨_,add_head (v _ List.mem_cons_self) a e,rfl,fun _ => subset_union_left⟩

end Move
end

end HP3D.Profile.Runs.Strip
