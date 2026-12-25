module

public import SquareFold.DrawingPass

/-! The decoder can stop with either or both pending lists
nonempty. Their sites can remain on the odd terminal arc. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Record)

namespace Pending
variable {r z s : Record} {R A B : ℤ} {M : ℤ → Prop}

theorem cover (p : Pending r R A B M) (h : Replay.covers r z = true) :
    Pending z R A B M := by
  simp only [Replay.covers,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨?_,h.1.1.1 ▸ p.left,h.1.1.2 ▸ p.right,p.room⟩
  rcases h.2 with e|⟨a,b⟩
  · rw [← e]
    exact p.face
  exact Or.inl (weaken_bits a b).1

theorem follow {n w : ℕ} (p : Pending r R A B M) (use : Replay.follow n r w = some z) :
    ∃ d e, Pass r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  have same (eq : r=z) : ∃ d e, Pass r z R d e M ∧
      Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
    subst z
    exact ⟨0,0,.idle _ _ p.positive,by simpa using p⟩
  induction n generalizing w r R A B M with
  | zero => exact same (Option.some.inj use)
  | succ n ih =>
    rw [Replay.follow] at use
    split at use
    · exact same (Option.some.inj use)
    cases h : Replay.move r (w%4096-1) with
    | none => simp [h] at use
    | some t =>
      rw [h,Option.bind_some] at use
      obtain ⟨d,e,u,v,c,ok,q⟩ := p.move h
      have pass : Pass r t R d e M := .step u v c ok
      obtain ⟨a,b,tail,rest⟩ := ih q use (fun eq => by
        subst z
        exact ⟨0,0,.idle _ _ q.positive,by simpa using q⟩)
      refine ⟨d+a,e+b,pass.trans tail,?_⟩
      rw [show R-(d+a)-(e+b)=R-d-e-a-b by omega,show A-(d+a)=A-d-a by omega,
        show B-(e+b)=B-e-b by omega]
      simpa only [add_assoc] using rest

theorem after_feed {w : ℕ} (p : Pending r R A B M)
    (use : Replay.follow 4 r w = some s) (h : Replay.covers s z = true) :
    ∃ d e, Pass r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  obtain ⟨d,e,a,q⟩ := p.follow use
  have next := a.trans (Pass.cover q.positive h)
  rw [add_zero,add_zero] at next
  exact ⟨d,e,next,q.cover h⟩

theorem close {n w : ℕ} (p : Pending r R A B M) (odd : R%2=1)
    (use : Replay.follow n r w = some s) (h : Replay.covers s z = true) :
    ∃ d e k, Pass r z R d e M ∧ Nonempty (Stack r.face R M k) ∧
      z.value-r.value + Opening.loss R - Opening.loss (R-d-e) ≤ 2*(k:ℤ) := by
  obtain ⟨d,e,a,q⟩ := p.follow use
  have := a.parity
  have next := a.trans (Pass.cover q.positive h)
  rw [add_zero,add_zero] at next
  obtain ⟨k,b,c⟩ := next.attach (l := 0) ⟨.stop q.positive (by omega)⟩
  exact ⟨d,e,k,next,b,by simpa using c⟩

end Pending
end SquareFold.Drawing
