module

public import CubicHP.OctetBranch

/-! Two contacts on the same returning corner, or a further
contact on the third-last site of the hook. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

variable {u v : ℕ → ℕ} {H : ℕ → Prop} {f : Line} {d n i j k m : ℕ}

theorem Raised.cornerTwo (a : Raised f j) (l : j+3 ≤ d) (o : (d-j)%2 = 1)
    (p : Wins f j H k) (x : H 0) (y : H (d-1)) (z : H i) (pos : 0 < i)
    (u : i ≤ j) (e : f i = (0,1,-1)) :
    Template false false false d H (k+2) (finish f j d) := by
  apply a.template l o
  have corner : finish f j d (d-1) = (0,1,0) := by
    rw [finish_right _ _ (by omega),show d-1-(j+1) = 2*((d-j-3)/2)+1 by omega,hook_corner]
  obtain ⟨E,b,h⟩ := p
  have ne (t : ℕ) : (t,d-1) ∉ E := by
    intro bad
    have r : d-1 ≤ j := (h _ bad).bound
    omega
  refine ⟨insert (i,d-1) (insert (0,d-1) E),?_,?_⟩
  · have sep : (i,d-1) ∉ insert (0,d-1) E := by simp [ne,pos.ne']
    rw [Finset.card_insert_of_notMem sep,Finset.card_insert_of_notMem (ne 0)]
    omega
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|hw
  · refine ⟨by simp,by simp; omega,z,y,?_⟩
    change Adj (finish f j d i) (finish f j d (d-1))
    rw [finish_left _ u,e,corner]
    decide
  rcases Finset.mem_insert.mp hw with rfl|hw
  · refine ⟨by simp,by simp; omega,x,y,?_⟩
    change Adj (finish f j d 0) (finish f j d (d-1))
    rw [finish_left _ (Nat.zero_le _),a.first,corner]
    decide
  obtain ⟨b',s,r,t,q⟩ := h w hw
  exact ⟨by omega,s,r,t,by rw [finish_left _ (by omega),finish_left _ b']; exact q⟩

namespace Batch

theorem trim (p : Batch H d n m u v) (k : ℕ) (l : k ≤ m) : Batch H d n k u v :=
  ⟨p.start,p.even,p.out,p.marks,fun _ b => p.late _ (b.trans l),
    fun _ _ e b => p.strict _ _ e (b.trans l),p.sep⟩

variable (p : Batch H d n (n+3) u v)
include p

theorem extraOne (h : H (u 0)) (endAt : v (n+3)+1 = d) :
    Template false false false d H (2*n+3) (raisedPath d n (n+1) u v) := by
  have q := p.order (show n ≤ n+1 by omega) (by omega)
  have := p.spacing (show n+1 < n+3 by omega) le_rfl
  have := p.even
  have := (p.late (n+1) (by omega)).2.1
  have z : 0 < u 0 := p.out.start
  exact (p.raised (show n ≤ n+1 by omega) (by omega)).cornerTwo (by omega) (by omega)
    (p.full (by omega) (by omega)) p.start
    ((show v (n+3) = d-1 by omega) ▸ (p.late (n+3) le_rfl).2.2) h z
    (q.separated (Nat.zero_le _) (Nat.zero_le _)).le (q.early (Nat.zero_le _))

theorem extraThree (x : u 0 = 2) (h : H (u 0)) (l : 1 ≤ n) (endAt : v (n+3)+3 = d) :
    Template false false false d H (2*n+3) (shallow d n u v) := by
  have s := (p.trim (n+2) (by omega)).spare
  have w := s.payment (f := bonus n (v 1) u (turnBack v (n+2))) (z := 1)
    (fun _ a => s.early x a) (fun _ a => s.late a) (s.extra x)
    p.marks (fun i _ => (p.late (n+2-i) (by omega)).2.2) (p.late 1 (by omega)).2.2
    (fun b => False.elim (b h))
  have := p.spacing (show n+2 < n+3 by omega) le_rfl
  have := p.even
  have := (p.late (n+2) (by omega)).2.1
  exact (s.raised x).thirdLast (by change v (n+2)+5 ≤ d; omega)
    (by change (d-v (n+2))%2 = 1; omega) w
    (s.separated l (Nat.zero_le _)).le (s.early x l) (p.marks.rest 1 (by decide) l)
    ((show v (n+3) = d-3 by omega) ▸ (p.late (n+3) le_rfl).2.2)

end Batch
end CubicHP.Ratio.Single
