module

public import FccHP.CenterCount

/-! Distinct incident lengths exclude the same-face alternative. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {N k M : ℕ} {i j : Idx w}

/-- This is a condition entirely on the word and the length cutoffs. -/
def Unequal (k M : ℕ) (i : Idx w) :=
  ∀ b c : Piece w k M, b.finish ∈ bonded i → c.finish ∈ bonded i →
    b.finish ≠ c.finish → b.len ≠ c.len

namespace Fold.Bounded
variable {x d v p q : Site} {l u : ℤ → ℤ} {y z t : ℤ} (a : f.Bounded x d v p q N k M l u)

theorem alternatives (h : a.Correct y z t i) (b : Piece w k M) (g : b.finish ∈ bonded i) :
    b.len = 2*(z-y).toNat ∨ b.len = 2*(t-z).toNat := by
  rcases h _ g with ⟨c,e,r⟩|⟨c,e,r⟩
  · have eq := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    exact .inl (by rw [eq]; exact r.width)
  · have eq := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    exact .inr (by rw [eq]; exact r.width)

def Both (y z t : ℤ) (i : Idx w) :=
  ∃ b c : Piece w k M, bonded i = {b.finish,c.finish} ∧ b.finish ≠ c.finish ∧
    a.slab.bottom.Traverses b y (z-1) (2*(z-y).toNat) (fun r => y+r) ∧
    a.slab.top.Traverses c t (z+1) (2*(t-z).toNat) (fun r => t-r)

theorem two_faces (h : a.Correct y z t i) (size : (bonded i).card = 2)
    (distinct : Unequal k M i) : a.Both y z t i := by
  obtain ⟨j,r,ne,eq⟩ := Finset.card_eq_two.mp size
  have hj : j ∈ bonded i := by rw [eq]; exact Finset.mem_insert_self _ _
  have hr : r ∈ bonded i := by rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
  rcases h _ hj with ⟨b,rfl,low⟩|⟨b,rfl,up⟩ <;>
    rcases h _ hr with ⟨c,rfl,low'⟩|⟨c,rfl,up'⟩
  · exact (distinct b c hj hr ne (low.width.trans low'.width.symm)).elim
  · exact ⟨b,c,eq,ne,low,up'⟩
  · exact ⟨c,b,by rw [eq,Finset.pair_comm],ne.symm,low',up⟩
  · exact (distinct b c hj hr ne (up.width.trans up'.width.symm)).elim

end Fold.Bounded
end FccHP
