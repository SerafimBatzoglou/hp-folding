module

public import SquareFold.CutSigned
public import SquareFold.DrawingHistory

/-! Strengthening of DrawingPass, DrawingFollow, DrawingFront, DrawingInitial, DrawingHistory with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Drawing
open Replay (Record)
open Opening (loss)
open Rung.Layer (point)

structure Transit (r z : Record) (R d e : ℤ) (M : ℤ → Prop) : Prop where
  left : 0 ≤ d
  right : 0 ≤ e
  room : d+e < R
  parity : d%2=e%2
  attach : ∀ {l}, Nonempty (Summit z.face (R-d-e) (fun i => M (d+i)) l) →
    ∃ k, Nonempty (Summit r.face R M k) ∧
      z.value-r.value + loss R - loss (R-d-e) + 2*l ≤ 2*(k:ℤ)

namespace Transit
variable {r z s : Record} {R d e p q : ℤ} {M : ℤ → Prop}

theorem idle (r : Record) (M : ℤ → Prop) (hr : 0 < R) : Transit r r R 0 0 M := by
  refine ⟨le_rfl,le_rfl,by omega,rfl,?_⟩
  intro l h
  simp only [sub_zero,zero_add] at h
  exact ⟨l,h,by simp⟩

theorem step (hd : 2 ≤ d) (he : 2 ≤ e) (room : d+e < R)
    (p : Supplies r.face z.face d e R M (z.value-r.value)) :
    Transit r z R d e M := by
  obtain ⟨j,v,route⟩ := p
  refine ⟨by omega,by omega,room,route.parity,?_⟩
  intro l h
  refine ⟨_,route.attach h,?_⟩
  unfold point loss
  split_ifs <;> omega

theorem trans (a : Transit r z R d e M) (b : Transit z s (R-d-e) p q (fun i => M (d+i))) :
    Transit r s R (d+p) (e+q) M := by
  have := a.room
  have := b.room
  have := a.parity
  have := b.parity
  refine ⟨add_nonneg a.left b.left,add_nonneg a.right b.right,by omega,by omega,?_⟩
  intro l tail
  rw [show R-(d+p)-(e+q)=R-d-e-p-q by omega] at tail ⊢
  simp only [add_assoc] at tail
  obtain ⟨m,middle,g⟩ := b.attach tail
  obtain ⟨k,outer,h⟩ := a.attach middle
  exact ⟨k,outer,by omega⟩

theorem cover (hr : 0 < R) (h : Replay.covers r z = true) : Transit r z R 0 0 M := by
  simp only [Replay.covers,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨le_rfl,le_rfl,by omega,rfl,?_⟩
  intro l tail
  simp only [sub_zero,zero_add] at tail ⊢
  obtain ⟨t⟩ := tail
  exact ⟨l,⟨.forget h.2 le_rfl t⟩,by omega⟩

end Transit
end SquareFold.Drawing

namespace SquareFold.Drawing
open Replay (Record)

namespace Pending
variable {r z s : Record} {R A B : ℤ} {M : ℤ → Prop}

theorem follow_up {n w : ℕ} (p : Pending r R A B M) (use : Replay.follow n r w = some z) :
    ∃ d e, Transit r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  have same (eq : r=z) : ∃ d e, Transit r z R d e M ∧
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
      obtain ⟨d,e,u,v,c,ok,q⟩ := p.move_up h
      have pass : Transit r t R d e M := .step u v c ok
      obtain ⟨a,b,tail,rest⟩ := ih q use (fun eq => by
        subst z
        exact ⟨0,0,.idle _ _ q.positive,by simpa using q⟩)
      refine ⟨d+a,e+b,pass.trans tail,?_⟩
      rw [show R-(d+a)-(e+b)=R-d-e-a-b by omega,show A-(d+a)=A-d-a by omega,
        show B-(e+b)=B-e-b by omega]
      simpa only [add_assoc] using rest

end Pending
end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP
open Replay (Feed Record)
open Opening (loss)

structure SummitFront {w : Word} (t : Finset (Idx w)) (z : Record) (C H : ℤ) (W : ℤ → Prop) where
  R : ℤ
  A : ℤ
  B : ℤ
  M : ℤ → Prop
  pend : Pending z R A B M
  order : Aligned z
  odd : R%2=1
  rest : C=R-A-B
  embed : ∀ i, 0 ≤ i → i ≤ C → W i → M (A+i)
  collect : ∀ {k}, Nonempty (Summit z.face R M k) →
    ∃ f : Slim w, z.value + H - loss R + 2*k ≤ 2*(paid f t:ℤ)

namespace SummitFront
variable {w : Word} {t : Finset (Idx w)} {r s z : Record} {C H d e : ℤ}
  {W : ℤ → Prop} {b : Feed} {m n code digit : ℕ}

theorem finish (p : SummitFront t z C H W) :
    ∃ f : Slim w, z.value+H-loss C ≤ 2*(paid f t:ℤ) := by
  obtain ⟨f,q⟩ := p.collect (k := 0) ⟨.stop p.pend.positive p.odd⟩
  have := p.pend.left.len
  have := p.pend.right.len
  have := p.rest
  have := p.pend.room
  refine ⟨f,?_⟩
  unfold loss at q ⊢
  split_ifs at q ⊢ <;> omega

theorem follow (p : SummitFront t r C H W) (use : Replay.follow n r code = some s)
    (cov : Replay.covers s z = true) : Nonempty (SummitFront t z C H W) := by
  obtain ⟨u,v,pass,q⟩ := p.pend.follow_up use
  have next := pass.trans (Transit.cover q.positive cov)
  rw [add_zero,add_zero] at next
  have := p.odd
  have := next.parity
  have := p.rest
  refine ⟨⟨_,_,_,_,q.cover cov,(p.order.follow use).cover cov,by omega,by omega,?_,?_⟩⟩
  · intro i l h m
    rw [show u+(p.A-u+i)=p.A+i by omega]
    exact p.embed _ l h m
  intro l tail
  obtain ⟨k,inside,ok⟩ := next.attach tail
  obtain ⟨f,c⟩ := p.collect inside
  exact ⟨f,by omega⟩

theorem seed (p : SummitFront t r C H W) (fo : Offered b) (step : FeedStep m b C d e W)
    (use : Replay.seed m r b digit = some s) :
    Nonempty (SummitFront t s (C-d-e) (H+b.price) (fun i => W (d+i))) := by
  obtain ⟨q,a,face,value⟩ := p.pend.seed p.order fo step p.rest p.embed use
  have := p.rest
  have := step.left.len
  have := step.right.len
  refine ⟨⟨_,_,_,_,q,a,p.odd,by omega,?_,?_⟩⟩
  · intro i l h m
    rw [add_assoc]
    exact p.embed _ (by omega) (by omega) m
  intro k inner
  rw [face] at inner
  obtain ⟨f,h⟩ := p.collect inner
  exact ⟨f,by omega⟩

theorem run (p : SummitFront t r C H W) (fo : Offered b) (step : FeedStep m b C d e W)
    (use : Replay.run m r b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (SummitFront t z (C-d-e) (H+b.price) (fun i => W (d+i))) := by
  rw [Replay.run] at use
  cases h : Replay.seed m r b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    obtain ⟨q⟩ := p.seed fo step h
    exact q.follow use cov

end SummitFront
end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Replay (Feed Record)
open Opening (Ready arcLength loss)

variable {w : Word} {t : Finset (Idx w)} {z s : Record} {C K : ℤ}
  {W : ℤ → Prop} {b : Feed} {digit code : ℕ}

theorem Initial.front_up (p : Initial t z digit C K W)
    (fo : Offered b) (use : Replay.seed 3 Replay.start b digit = some z) :
    Nonempty (SummitFront t z C (b.price+K) W) := by
  obtain ⟨face,order⟩ := initial_order fo use
  have := p.room
  have := p.rest
  have pend : Pending z p.R p.A p.B (Present t (p.R+arcLength p.a digit) p.s) :=
    ⟨face,p.left,p.right,by omega⟩
  refine ⟨⟨_,_,_,_,pend,order,p.inward,p.rest,p.embed,?_⟩⟩
  rintro k ⟨tail⟩
  obtain ⟨f,h⟩ := Opening.seed_slim t use p.pos p.odd pend.positive
    p.fits p.lo p.hi p.marks tail
  have := p.credit
  exact ⟨f,by omega⟩

theorem Starts.run_up (p : Starts t b C K W) (fo : Offered b)
    (use : Replay.run 3 Replay.start b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (SummitFront t z C (b.price+K) W) := by
  rw [Replay.run] at use
  cases h : Replay.seed 3 Replay.start b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    obtain ⟨i⟩ := p h
    obtain ⟨q⟩ := i.front_up fo h
    exact q.follow use cov

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP
open Replay (Feed Record Path Schedule total)
open Opening (loss)

variable {w : Word} {t : Finset (Idx w)} {K C H : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m : ℕ} {r : Record} {marked : Bool} {es : List Replay.Event}

theorem Layout.front_up (h : Layout t K bs C W) (fo : ∀ b ∈ bs, Offered b) (q : Path bs m r) :
    Nonempty (SummitFront t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        p.run_up (fo b List.mem_cons_self) use cov
  | @next bs C W b d e p step ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih (fun _ e => fo _ (List.mem_cons_of_mem _ e)) prev
      rw [path_mode prev] at use
      have result := old.run (fo b List.mem_cons_self) step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.paid_up (h : Layout t K bs C W) (legal : Replay.Legal marked bs m)
    (q : Path bs m r) :
    ∃ f : Slim w, r.value+total bs+K-loss C ≤ 2*(SquareFold.paid f t:ℤ) := by
  obtain ⟨front⟩ := h.front_up (legal_offers legal) q
  obtain ⟨f,a⟩ := front.finish
  exact ⟨f,by omega⟩

theorem Layout.bound_up (h : Layout t K bs C W) (schedule : Schedule marked es bs m H)
    (one : m=1 → K-loss C ≤ 0) :
    ∃ f : Slim w, H+K-loss C ≤ 2*max 2 (SquareFold.paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := schedule.guarantee
  obtain ⟨f,p⟩ := h.paid_up schedule.legal q
  exact ⟨f,by omega⟩

end SquareFold.Drawing
