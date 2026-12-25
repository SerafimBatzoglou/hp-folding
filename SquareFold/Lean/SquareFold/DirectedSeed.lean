module

public import SquareFold.DirectedCheck

/-! On a change of center, suppress the outstanding sites and
add two to the next gap for each arm with a nonempty backlog. -/
@[expose] public section
namespace SquareFold.Directed
open Replay (Feed Record Gaps span)

variable {x y : Gaps} {A B C R d e : ℤ} {M W : ℤ → Prop}

theorem Strand.merge_ok (p : Strand x A M) (ev : span x % 2 = 0)
    (ne : y ≠ []) (q : Strand y d (fun i => M (A+i))) :
    Strand (merge x y) (A+d) M := by
  cases x with
  | nil =>
    cases p
    cases y with
    | nil => contradiction
    | cons n ys => simpa [merge] using q
  | cons z xs =>
    have ge := p.nonempty (by simp)
    have lo := p.size.lower
    have pe := p.size.parity
    cases q with
    | nil => contradiction
    | @step n a b ys _ _ hn sz t =>
      rw [← add_assoc]
      refine step (n := n+2) p.first (by omega) ?_ ?_
      · obtain ⟨l,r,_⟩ := sz
        exact ⟨by omega,by omega,by omega⟩
      simpa only [List.tail_cons,add_assoc] using t

structure FeedStep (m : ℕ) (b : Feed) (C d e : ℤ) (W : ℤ → Prop) : Prop where
  prev : m ≠ 3
  a : b.a ≠ []
  bne : b.b ≠ []
  left : Strand b.a d W
  right : Strand b.b e (fun i => W (C-i))
  room : d+e < C

variable {r z : Record} {b : Feed} {m digit : ℕ}

theorem Pending.seed_ok (p : Pending r R A B M) (s : FeedStep m b C d e W)
    (rest : C = R-A-B) (embed : ∀ i, 0 ≤ i → i ≤ C → W i → M (A+i))
    (use : seed m r b digit = some z) :
    Pending z R (A+d) (B+e) M ∧ z.face = r.face ∧ z.value+b.price=r.value := by
  have := s.room
  have := s.left.len
  have := s.right.len
  have x := s.left.map (N := fun i => M (A+i)) (fun i l u => embed i l (by omega))
  have y := s.right.map (N := fun i => M (R-(B+i))) (fun i l u w => by
    rw [show R-(B+i)=A+(C-i) by omega]
    exact embed _ (by omega) (by omega) w)
  rw [seed,ite_eq_right s.prev] at use
  split at use
  · obtain rfl := Option.some.inj use
    exact ⟨⟨p.face,p.left.append x,p.right.append y,by omega⟩,rfl,sub_add_cancel _ _⟩
  split at use
  · rename_i tests
    obtain rfl := Option.some.inj use
    exact ⟨⟨p.face,p.left.merge_ok tests.1 s.a x,p.right.merge_ok tests.2 s.bne y,
      by omega⟩,rfl,sub_add_cancel _ _⟩
  contradiction

end SquareFold.Directed
