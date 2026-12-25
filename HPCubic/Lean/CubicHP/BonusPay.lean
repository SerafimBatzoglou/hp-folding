module

public import CubicHP.BonusRun

/-! Forbid the extra time in the ordinary contact ledger, then insert
one new HH pair. The extra corner is reached at the specified time. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

variable {u v : ℕ → ℕ} {H : ℕ → Prop} {f : Line} {n d k e i j z : ℕ}

theorem insert_extra (w : Wins f d (fun t => H t ∧ t ≠ e) k)
    (h : Hit f d H (i,e)) : Wins f d H (k+1) := by
  obtain ⟨E,l,m⟩ := w
  have q : (i,e) ∉ E := fun b => (m _ b).right.2 rfl
  refine ⟨insert (i,e) E,?_,?_⟩
  · rw [Finset.card_insert_of_notMem q]
    omega
  intro y b
  rcases Finset.mem_insert.mp b with rfl|b
  · exact h
  obtain ⟨a,s,p,r,t⟩ := m y b
  exact ⟨a,s,p.1,r.1,t⟩

namespace Spare
variable (s : Spare n u v e)
include s

theorem payment (early : ∀ i ≤ n, f (u i) = ray false false i z)
    (late : ∀ i ≤ n, f (v i) = ray true false i z) (extra : f e = ray false true (n+1) z)
    (m : Marked H n u) (l : ∀ i ≤ n, H (v i)) (y : H e)
    (b : ¬ H (u 0) → f (u 0+1) = ray false true 1 z) :
    Wins f (v 0) H (2*n+2) := by
  let G := fun j => H j ∧ j ≠ e
  have a (i) (p : i ≤ n) : u i + 1 < e := by
    have := s.out.mono p le_rfl
    have := s.beforeBend
    omega
  have r (i) (p : i ≤ n) : e < v i := by
    have := s.reverse p le_rfl
    have := s.afterBend
    omega
  have x : Marked G n u := by
    refine ⟨fun i h t => ⟨m.rest _ h t,by have := a i t; omega⟩,?_⟩
    have := a 0 (Nat.zero_le _)
    rcases m.head with h|⟨h,t,w⟩
    · exact .inl ⟨h,by omega⟩
    exact .inr ⟨h,t,w,by omega⟩
  have q : Links f G n z u v :=
    ⟨s.toOrdered,early,late,x,fun i p => ⟨l _ p,(r i p).ne'⟩,
      fun t => b (fun h => t ⟨h,by have := a 0 (Nat.zero_le _); omega⟩)⟩
  have p := q.paid le_rfl (fun _ => (a n le_rfl).trans (r n le_rfl))
  have hn : H (u n) := by
    rcases Nat.eq_zero_or_pos n with g|g
    · subst n
      exact m.head.resolve_right (by omega)
    exact m.rest _ g le_rfl
  apply insert_extra p (i := u n)
  refine ⟨(r 0 (by omega)).le,a n le_rfl,hn,y,?_⟩
  change Adj (f (u n)) (f e)
  rw [early _ le_rfl,extra]
  simp [ray,Adj,dirs,Prod.mk_sub_mk]
  rfl

end Spare

def shallow (d n : ℕ) (u v : ℕ → ℕ) :=
  finish (bonus n (v 1) u (turnBack v (n+2))) (v (n+2)) d

namespace Batch
variable (p : Batch H d n (n+2) u v)
include p

theorem spare : Spare n u (turnBack v (n+2)) (v 1) := by
  refine ⟨p.order (by omega) le_rfl,(p.late _ (by omega : 1 ≤ n+2)).2.1,?_,?_⟩
  · have := p.sep
    have := p.spacing (show 0 < 1 by omega) (by omega)
    omega
  rw [turnBack,show n+2-n = 2 by omega]
  exact p.spacing (by omega) (by omega)

theorem shallow_ok (x : u 0 = 2) (h : H (u 0)) (e : v (n+2)+3 ≤ d) :
    Template false false false d H (2*n+2) (shallow d n u v) := by
  have q := p.spare
  have w := q.payment (f := bonus n (v 1) u (turnBack v (n+2))) (z := 1)
    (fun _ a => q.early x a) (fun _ a => q.late a) (q.extra x)
    p.marks (fun i _ => (p.late (n+2-i) (by omega)).2.2) (p.late 1 (by omega)).2.2
    (fun b => False.elim (b h))
  have := p.even
  have := (p.late (n+2) le_rfl).2.1
  exact (q.raised x).paid e (by change (d-v (n+2))%2 = 1; omega) w

end Batch
end CubicHP.Ratio.Single
