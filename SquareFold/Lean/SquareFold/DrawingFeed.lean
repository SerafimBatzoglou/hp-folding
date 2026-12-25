module

public import SquareFold.DrawingSwitch

/-! A feed specifies two advances measured from the last offered
sites, regardless of which sites a particular decoder has consumed. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Feed Record Gaps crossed)

variable {x : Gaps} {A B C R d e : ℤ} {M N W : ℤ → Prop}

theorem Chain.map (a : Chain x d M) (p : ∀ i, 0 ≤ i → i ≤ d → M i → N i) :
    Chain x d N := by
  induction a generalizing N with
  | nil m => exact .nil (p _ le_rfl le_rfl m)
  | @step n d r xs M m l size mark tail ih =>
    have := tail.len
    have := size.lower
    refine .step (p _ le_rfl (by omega) m) l size
      (fun h => p _ (by omega) (by omega) (mark h)) ?_
    exact ih (fun i a b => p _ (by omega) (by omega))

def incoming (change : Bool) (xs : Gaps) := if change then 3::xs.tail else xs

structure FeedStep (m : ℕ) (b : Feed) (C d e : ℤ) (W : ℤ → Prop) : Prop where
  prev : m ≠ 3
  left : Chain (incoming (crossed m != crossed b.mode) b.a) d W
  right : Chain (incoming (crossed m != crossed b.mode) b.b) e (fun i => W (C-i))
  room : d+e < C

structure Offered (b : Feed) : Prop where
  mode : b.mode ≠ 3
  a : EvenList b.a
  bEven : EvenList b.b

def checkFeed (b : Feed) : Bool :=
  b.mode != 3 && b.a.all (fun i => i%2 == 0) && b.b.all (fun i => i%2 == 0)

theorem checked : ∀ k : Bool, ∀ i : Fin 6, (Replay.inputs k i.val).all checkFeed = true :=
  by decide +kernel

theorem offered {k : Bool} {m : ℕ} {b : Feed} (u : b ∈ Replay.inputs k m) : Offered b := by
  have mm : m ≤ 3 ∨ m = 4 ∨ 4 < m := by omega
  have q : checkFeed b = true := by
    rcases mm with h|rfl|h
    · exact List.all_eq_true.mp (checked k ⟨m,by omega⟩) b u
    · simp [Replay.inputs] at u
    have eq : Replay.inputs k m = Replay.inputs k 5 := by
      simp [Replay.inputs,Replay.plainInputs,Replay.blockInputs,crossed,
        show m ≠ 4 by omega,show m ≠ 0 by omega,show m ≠ 3 by omega,
        show m ≠ 1 by omega,show m ≠ 2 by omega]
    rw [eq] at u
    exact List.all_eq_true.mp (checked k 5) b u
  simp only [checkFeed,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at q
  exact ⟨q.1.1,q.1.2,q.2⟩

variable {r z : Record} {b : Feed} {m digit : ℕ}

theorem Pending.seed (p : Pending r R A B M) (a : Aligned r)
    (fo : Offered b) (s : FeedStep m b C d e W)
    (rest : C = R-A-B) (embed : ∀ i, 0 ≤ i → i ≤ C → W i → M (A+i))
    (use : Replay.seed m r b digit = some z) :
    Pending z R (A+d) (B+e) M ∧ Aligned z ∧ z.face = r.face ∧
      z.value+b.price=r.value := by
  have := s.room
  have := s.left.len
  have := s.right.len
  have x := s.left.map (N := fun i => M (A+i)) (fun i l u => embed i l (by omega))
  have y := s.right.map (N := fun i => M (R-(B+i))) (fun i l u w => by
    rw [show R-(B+i)=A+(C-i) by omega]
    exact embed _ (by omega) (by omega) w)
  rw [Replay.seed,ite_eq_right s.prev] at use
  split at use
  · rename_i sw
    rw [incoming,ite_eq_left sw] at x y
    split at use
    · contradiction
    rename_i tests
    obtain rfl := Option.some.inj use
    exact ⟨⟨p.face,p.left.switched a.a (fun h => tests (.inl h)) x,
      p.right.switched a.b (fun h => tests (.inr h)) y,by omega⟩,
      ⟨fo.a.tail,fo.bEven.tail⟩,rfl,sub_add_cancel _ _⟩
  rename_i sw
  rw [incoming,ite_eq_right sw] at x y
  obtain rfl := Option.some.inj use
  exact ⟨⟨p.face,p.left.append x,p.right.append y,by omega⟩,
    ⟨a.a.add fo.a,a.b.add fo.bEven⟩,rfl,sub_add_cancel _ _⟩

end SquareFold.Drawing
