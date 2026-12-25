module

public import SquareFold.DirectedMove

/-! Consume concrete prefixes and transport the closing loss.
The pass inequality needs positivity on both arms, including
when one is a single step. -/
@[expose] public section
namespace SquareFold.Directed
open Replay (Record)
open Drawing (valid Produces Pass)
open Drawing.Opening (loss)
open Rung.Layer (point)

structure Pending (z : Record) (R A B : ℤ) (M : ℤ → Prop) : Prop where
  face : valid z.face
  left : Strand z.a A M
  right : Strand z.b B (fun i => M (R-i))
  room : A+B < R

variable {r s z : Record} {R A B d e : ℤ} {M : ℤ → Prop}

theorem positive_step (hd : 1 ≤ d) (he : 1 ≤ e) (room : d+e < R)
    (p : Produces r.face z.face d e R M (z.value-r.value)) :
    Pass r z R d e M := by
  obtain ⟨j,v,route⟩ := p
  refine ⟨by omega,by omega,room,route.parity,?_⟩
  intro l h
  refine ⟨_,route.attach h,?_⟩
  unfold point loss
  split_ifs <;> omega

namespace Pending

theorem positive (p : Pending z R A B M) : 0 < R := by
  have := p.left.len
  have := p.right.len
  have := p.room
  omega

theorem step {w : ℕ} (p : Pending r R A B M) (use : move r w = some z) :
    ∃ d e, Pass r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  obtain ⟨i,j,t,side,g,v,li,ui,lj,uj,opt,rfl⟩ := decoded use
  obtain ⟨d,a,da,x,xs⟩ := p.left.split i
  obtain ⟨e,b,eb,y,ys⟩ := p.right.split j
  have l : 0 < (r.a.take i).length := by rw [List.length_take]; omega
  have u : 0 < (r.b.take j).length := by rw [List.length_take]; omega
  have := x.size.lower
  have := y.size.lower
  have := x.nonempty l
  have := y.nonempty u
  have := xs.len
  have := ys.len
  have := p.room
  have q := oriented x y l u p.face (by omega) opt
  refine ⟨d,e,positive_step (by omega) (by omega) (by omega) ?_,?_,?_,?_,by omega⟩
  · simpa only [add_sub_cancel_left] using q
  · obtain ⟨_,_,h⟩ := q
    exact h.ends.2
  · rw [show A-d=a by omega]
    exact xs
  rw [show B-e=b by omega,show (fun i => M (d+(R-d-e-i))) =
    (fun i => M (R-(e+i))) by funext i; rw [show d+(R-d-e-i)=R-(e+i) by omega]]
  exact ys

theorem cover (p : Pending r R A B M) (h : Replay.covers r z = true) :
    Pending z R A B M := by
  simp only [Replay.covers,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨?_,h.1.1.1 ▸ p.left,h.1.1.2 ▸ p.right,p.room⟩
  rcases h.2 with e|⟨a,b⟩
  · rw [← e]
    exact p.face
  exact Or.inl (Drawing.weaken_bits a b).1

end Pending

def follow : ℕ → Record → ℕ → Option Record
  | 0,r,_ => some r
  | n+1,r,w =>
    if w%4096 = 0 then some r else
    (move r (w%4096-1)).bind fun s => follow n s (w/4096)

theorem Pending.follow_ok {n w : ℕ} (p : Pending r R A B M) (use : follow n r w = some z) :
    ∃ d e, Pass r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  have same (eq : r=z) : ∃ d e, Pass r z R d e M ∧
      Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
    subst z
    exact ⟨0,0,.idle _ _ p.positive,by simpa using p⟩
  induction n generalizing w r R A B M with
  | zero => exact same (Option.some.inj use)
  | succ n ih =>
    rw [follow] at use
    split at use
    · exact same (Option.some.inj use)
    cases h : move r (w%4096-1) with
    | none => simp [h] at use
    | some t =>
      rw [h,Option.bind_some] at use
      obtain ⟨d,e,a,q⟩ := p.step h
      obtain ⟨u,v,b,rest⟩ := ih q use (fun eq => by
        subst z
        exact ⟨0,0,.idle _ _ q.positive,by simpa using q⟩)
      refine ⟨d+u,e+v,a.trans b,?_⟩
      rw [show R-(d+u)-(e+v)=R-d-e-u-v by omega,show A-(d+u)=A-d-u by omega,
        show B-(e+v)=B-e-v by omega]
      simpa only [add_assoc] using rest

end SquareFold.Directed
