module

public import SquareFold.SiteStart

/-! A priced chronological prefix has two absolute tips. Pay for
a possible unit end immediately. There can be no further event
after an actual unit end. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing
open Replay (Feed Event translate dues Schedule admissible crossed)
open Drawing.Opening (loss)

def History {w : Word} (b : Board w) (m : Bool) (mode : ℕ) (x y cost : ℤ) :=
  ∃ es fs H K, Schedule m es fs mode H ∧ Layout b.sites K fs (gap x y) (b.after x) ∧
    cost ≤ H+K-loss (gap x y) ∧ (mode=1 → K ≤ 0)

variable {w : Word} {b : Board w} {m : Bool} {p : ℕ} {u v x y c d e : ℤ} {z : Event}

namespace History

theorem place (h : History b m p x y c) : Nonempty (Placement b.sites m c) := by
  obtain ⟨es,fs,H,K,s,l,a,o⟩ := h
  exact ⟨⟨es,fs,p,H,K,_,_,s,l,a,fun i => by have := o i; unfold loss; split <;> omega⟩⟩

theorem reduce (h : History b m p x y c) (le : d ≤ c) : History b m p x y d := by
  obtain ⟨es,fs,H,K,s,l,a,o⟩ := h
  exact ⟨es,fs,H,K,s,l,le.trans a,o⟩

theorem first {k : ℕ} (ok : admissible m 3 z)
    (a : Chain (translate m 3 z).a.tail d (b.after x))
    (r : Chain (translate m 3 z).b.tail e (fun i => b.right (y+i)))
    (room : 0 < gap (x+d) (y+e)) (far : gap x y < b.n) (odd : gap x y%2=1)
    (q : Outside b x y k) (one : (translate m 3 z).mode = 1 → k=0)
    (bill : c ≤ dues m 3 z + (2*k-loss (b.n-gap x y))-loss (gap (x+d) (y+e))) :
    History b m (translate m 3 z).mode (x+d) (y+e) c := by
  have l := begin_layout (initial a r room far odd q) (Replay.offered ok)
  exact ⟨_,_,_,_,Schedule.nil.step ok,l,by omega,fun h => by
    have := one h
    unfold loss
    split <;> omega⟩

def side (p : ℕ) (f : Feed) (g : Replay.Gaps) := incoming (crossed p != crossed f.mode) g

theorem next (h : History b m p u v c) (np : p ≠ 3) (ok : admissible m p z)
    (a : Chain (side p (translate m p z) (translate m p z).a) (x-u) (b.after u))
    (r : Chain (side p (translate m p z) (translate m p z).b) (y-v)
      (fun i => b.right (v+i)))
    (room : 0 < gap x y)
    (bill : d ≤ c + dues m p z - loss (gap x y)) :
    History b m (translate m p z).mode x y d := by
  obtain ⟨es,fs,H,K,s,l,cost,_⟩ := h
  have id : p = Drawing.mode fs := by cases s <;> rfl
  have feed : FeedStep (Drawing.mode fs) (translate m p z) (gap u v) (x-u) (y-v) (b.after u) := by
    rw [← id]
    refine ⟨np,a,?_,by unfold gap at *; omega⟩
    simpa only [side,b.opposite] using r
  have layout := l.next feed
  rw [show gap u v-(x-u)-(y-v)=gap x y by unfold gap; omega,
      show (fun i => b.after u (x-u+i)) = b.after x by
        funext i; unfold Board.after; rw [show u+(x-u+i)=x+i by omega]] at layout
  refine ⟨_,_,_,_,s.step ok,layout,?_,?_⟩
  · unfold loss at *
    split_ifs at * <;> omega
  intro q
  exact (np ((Replay.mode_limit _ _ _).2 q).1).elim

end History
end SquareFold.Sites
