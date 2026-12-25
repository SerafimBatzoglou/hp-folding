module

public import CubicHP.StackRoundTrace

/-! Decode by recomputing the shorter forward prefix at each index. No test acceptance is required. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify
variable {L C : ℕ} {A : Amplifier L C}
  {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem} {n : U → ℕ}

theorem backward_fast (h : Machines A.step) (a : Supplies k x p)
    (len : Count k x n) (hi : ∀ u, n u ≤ Amplifier.rounds (p u))
    (z : ∀ u, (A.run (p u) (n u)).out.State)
    (b : Fast k x (fun u => binary (List.ofFn (z u)))) :
    Fast k x (fun u => binary (List.ofFn ((A.run (p u) (n u)).back (z u)))) := by
  choose y last first step using fun u => trace A (p u) (n u) (z u)
  let s := fun u i => binary (List.ofFn (y u i))
  have initial : Fast k x (fun u => s u (n u)) := by
    apply b.congr
    intro u
    rw [← last u]
  have prev : Retreat k x n s := by
    let input := fun v : Earlier n =>
      NPComplete.CookLevin.pairBits (x v.1)
        (NPComplete.CookLevin.pairBits (unary v.2.val) (s v.1 (v.2.val+1)))
    have r := Fast.refl (fun v : Earlier n => k v.1) input
    have src : Supplies (fun v : Earlier n => k v.1) input (fun v => p v.1) :=
      r.first.trans (Fast.pull a Sigma.fst)
    have forward := prefix_fast h src (n := fun v : Earlier n => v.2.val) r.second.first
      (fun v => v.2.isLt.le.trans (hi _))
    apply (h.back forward (fun v => y v.1 (v.2.val+1)) r.second.second).congr
    intro v
    unfold s
    rw [step v.1 _ v.2.isLt]
  apply (Fast.reverseFold (s := s) len initial (backward_size A a hi y) prev).congr
  intro u
  unfold s
  rw [first u]
  rfl

theorem iterate (h : Machines A.step) : Machines A.amplify := by
  constructor
  · apply Fast.poly ()
    have r : Supplies (fun _ => ()) problemBits id := Fast.refl _ _
    exact prefix_fast h r r.rows.clog (fun _ => le_rfl)
  · apply Fast.poly ()
    have r := Fast.refl (fun _ => ()) (encode A.amplify)
    have src : Supplies (fun _ => ()) (encode A.amplify) Sigma.fst := r.first
    exact backward_fast h src src.rows.clog (fun _ => le_rfl) Sigma.snd r.second

end CubicHP.Machine.Stack.Rounds
