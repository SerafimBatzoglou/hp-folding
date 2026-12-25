module

public import SquareFold.CutHistory
public import SquareFold.DirectedLayout

/-! Strengthening of DirectedShort, DirectedRoutes, DirectedMove, DirectedPass, DirectedFront, DirectedLayout with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Directed
open SquareHP Rung Drawing
open Rung.Layer (point)

variable {f : ℕ} {e R : ℤ} {M : ℤ → Prop}

theorem both_short_up (h : flat f) (room : 1+1 < R) (x : M 1) (y : M (R-1)) :
    Supplies f 3 1 1 R M 2 :=
  single_route_up (via_up (pair straight straight) (Ascends.pair_of rising_straight rising_straight) h (by unfold flat; decide) False.elim False.elim
    (fun _ => trivial) (fun _ => trivial) room
    ((pair straight straight).basic (n := R+1) room (by omega) x y))

theorem short_long_up (h : flat f) (a : east f) (l : 3 ≤ e) (p : e%2=1)
    (room : 1+e < R) (u : M 0) (v : M R) (x : M 1) (y : M (R-e)) :
    Uphill f 1 1 e R M (1+point (R-1-e)) := by
  let t := pair straight (short e (by omega) p)
  have q := t.pays_switch (n := R+1) room (by omega) u v x y
  rw [show point e=1 by unfold point; split <;> omega,show point 1=0 by decide] at q
  exact via_up t (Ascends.pair_of rising_straight rising_short) h (by unfold flat; decide) False.elim (fun _ => a)
    (fun _ => trivial) (by unfold east; omega) room q

theorem side_double_up (h : flat f) (a : east f) (l : 3 ≤ e) (p : e%2=1)
    (room : 1+(e+2) < R) (u : M 0) (v : M R) (x : M 1) (y : M (R-e)) (z : M (R-(e+2))) :
    Supplies f 6 1 (e+2) R M 6 := by
  have t := short_long_up h a l p (by omega) u v x y
  have g : flat 1 := by unfold flat; decide
  have w : west 1 := by decide
  have b : (2:ℤ) ≠ 2 → east 1 := by simp
  have xx : M (1+0) := by simpa using x
  have zz : M (1+(R-1-e-2)) := by rwa [show 1+(R-1-e-2)=R-(e+2) by omega]
  have q : Uphill 1 6 0 2 (R-1-e) (fun i => M (1+i)) (point (R-1-e-2)) :=
    .one (turn g w b le_rfl (by decide)) climb_turn t.ends.2 (Or.inr (Or.inl rfl)) (by omega)
      (turn_pays (M := fun i => M (1+i)) g w b le_rfl (by decide) xx zz)
  have r := t.join q
  rw [show point (R-1-e)=1 by unfold point; split <;> omega,add_zero,
      show R-1-e-2 = R-1-(e+2) by omega] at r
  exact ⟨2,rfl,r⟩

theorem short_pivot_up (l : 3 ≤ e) (p : e%2=1) (room : 1+e < R)
    (x : M 1) (y : M (R-e)) :
    Uphill 7 3 1 e R M (point (R-1-e)) :=
  Uphill.basic (lowStart l p) climb_start (Or.inr (Or.inr rfl)) (Or.inl (by decide))
    (Or.inl (by decide)) room x y

end SquareFold.Directed

namespace SquareFold.Directed
open Drawing

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem small_ok_up (a : Size E e) (b : Size U r) (l : 1 ≤ E) (p : E%2 = 1)
    (q : U%2 = 0) (room : 1+(e+r) < R)
    (o : M 0) (t : M R) (x : M 1) (y : M (R-e)) (z : M (R-(e+r)))
    (h : (g,v) ∈ small f E U) : Supplies f g 1 (e+r) R M v := by
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨b1,b2,b3⟩ := b
  rw [small] at h
  split at h
  · split at h
    · rename_i w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=1 by omega] at z ⊢
      exact both_short_up w.1 (by omega) x z
    contradiction
  have le : 3 ≤ e := by omega
  have pe : e%2=1 := by omega
  split at h
  · subst f
    have m := short_pivot_up le pe (by omega : 1+e < R) x y
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=e by omega]
      exact single_route_up m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact pair_route_up (m.extend (by unfold flat; decide) (by decide) (by intro; decide)
      (by omega) (by omega) room x z)
  split at h
  · have sf : flat f := by unfold flat; omega
    have ef : east f := by unfold east; omega
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=e by omega]
      exact pair_route_up (short_long_up sf ef le pe (by omega) o t x y)
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have er : r=2 := by omega
      subst r
      exact side_double_up sf ef le pe room o t x y z
    contradiction
  contradiction

theorem routes_ok_up (a : Size D d) (b : Size E e) (c : Size U r)
    (dl : 1 ≤ D) (el : 1 ≤ E) (room : d+(e+r) < R)
    (o : M 0) (t : M R) (x : M d) (y : M (R-e)) (z : M (R-(e+r)))
    (vf : valid f) (h : (g,v) ∈ routes f D E U) : Supplies f g d (e+r) R M v := by
  rw [routes] at h
  split at h
  · contradiction
  split at h
  · subst D
    have eq : d=1 := a.exactSmall (by decide)
    subst d
    exact small_ok_up b c el (by omega) (by omega) room o t x y z h
  split at h
  · contradiction
  have req : Request D E U d e r R M :=
    ⟨a,b,c,by omega,by omega,by omega,by omega,room,o,t,x,y,z⟩
  exact req.unsigned_up vf h

end SquareFold.Directed

namespace SquareFold.Directed
open Replay (Record Gaps span flip)
open Drawing (valid Supplies flip_rules flip_twice)

variable {x y : Gaps} {d e v R : ℤ} {M : ℤ → Prop} {f g t : ℕ}

theorem option_ok_up (a : Strand x d M) (b : Strand y e (fun i => M (R-i)))
    (l : 0 < x.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ options x y f t) : Supplies f g d e R M v := by
  rw [options] at opt
  split at opt
  · contradiction
  obtain ⟨p,q,eq,b₁,b₂⟩ := b.split t
  have h := b₁.nonempty (by rw [List.length_take]; omega)
  rw [eq]
  exact routes_ok_up a.size b₁.size b₂.size (a.nonempty l) h (by omega)
    a.first (by simpa using b.first) a.last b₁.last b₂.last hf opt

theorem oriented_up {side : Bool} (a : Strand x d M) (b : Strand y e (fun i => M (R-i)))
    (l : 0 < x.length) (u : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ pick x y f t side) :
    Supplies f (if side then flip g else g) d e R M v := by
  cases side with
  | false => exact option_ok_up a b l hf room opt
  | true =>
    have eq : (fun i => M (R-(R-i))) = M := by
      funext i
      rw [show R-(R-i)=i by omega]
    have q : Strand x d (fun i => M (R-(R-i))) := by rwa [eq]
    have rev := option_ok_up b q u (flip_rules hf).1 (by omega)
      (show (g,v) ∈ options y x (flip f) t from opt)
    have hit := rev.flip
    rwa [flip_twice,eq] at hit

end SquareFold.Directed

namespace SquareFold.Directed
open Replay (Record)
open Drawing (valid Supplies Transit)
open Drawing.Opening (loss)
open Rung.Layer (point)

variable {r s z : Record} {R A B d e : ℤ} {M : ℤ → Prop}

theorem positive_step_up (hd : 1 ≤ d) (he : 1 ≤ e) (room : d+e < R)
    (p : Supplies r.face z.face d e R M (z.value-r.value)) :
    Transit r z R d e M := by
  obtain ⟨j,v,route⟩ := p
  refine ⟨by omega,by omega,room,route.parity,?_⟩
  intro l h
  refine ⟨_,route.attach h,?_⟩
  unfold point loss
  split_ifs <;> omega

namespace Pending

theorem step_up {w : ℕ} (p : Pending r R A B M) (use : move r w = some z) :
    ∃ d e, Transit r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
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
  have q := oriented_up x y l u p.face (by omega) opt
  refine ⟨d,e,positive_step_up (by omega) (by omega) (by omega) ?_,?_,?_,?_,by omega⟩
  · simpa only [add_sub_cancel_left] using q
  · obtain ⟨_,_,h⟩ := q
    exact h.ends.2
  · rw [show A-d=a by omega]
    exact xs
  rw [show B-e=b by omega,show (fun i => M (d+(R-d-e-i))) =
    (fun i => M (R-(e+i))) by funext i; rw [show d+(R-d-e-i)=R-(e+i) by omega]]
  exact ys

end Pending

theorem Pending.follow_ok_up {n w : ℕ} (p : Pending r R A B M) (use : follow n r w = some z) :
    ∃ d e, Transit r z R d e M ∧ Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  have same (eq : r=z) : ∃ d e, Transit r z R d e M ∧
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
      obtain ⟨d,e,a,q⟩ := p.step_up h
      obtain ⟨u,v,b,rest⟩ := ih q use (fun eq => by
        subst z
        exact ⟨0,0,.idle _ _ q.positive,by simpa using q⟩)
      refine ⟨d+u,e+v,a.trans b,?_⟩
      rw [show R-(d+u)-(e+v)=R-d-e-u-v by omega,show A-(d+u)=A-d-u by omega,
        show B-(e+v)=B-e-v by omega]
      simpa only [add_assoc] using rest

end SquareFold.Directed

namespace SquareFold.Directed
open SquareHP
open Drawing (Summit Transit)
open Replay (Feed Record)
open Drawing.Opening (loss)

structure SummitFront {w : Word} (t : Finset (Idx w)) (z : Record) (C H : ℤ) (W : ℤ → Prop) where
  R : ℤ
  A : ℤ
  B : ℤ
  M : ℤ → Prop
  pend : Pending z R A B M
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

theorem follow (p : SummitFront t r C H W) (use : Directed.follow n r code = some s)
    (cov : Replay.covers s z = true) : Nonempty (SummitFront t z C H W) := by
  obtain ⟨u,v,pass,q⟩ := p.pend.follow_ok_up use
  have next := pass.trans (Transit.cover q.positive cov)
  rw [add_zero,add_zero] at next
  have := p.odd
  have := next.parity
  have := p.rest
  refine ⟨⟨_,_,_,_,q.cover cov,by omega,by omega,?_,?_⟩⟩
  · intro i l h m
    rw [show u+(p.A-u+i)=p.A+i by omega]
    exact p.embed _ l h m
  intro l tail
  obtain ⟨k,inside,ok⟩ := next.attach tail
  obtain ⟨f,c⟩ := p.collect inside
  exact ⟨f,by omega⟩

theorem seed (p : SummitFront t r C H W) (step : FeedStep m b C d e W)
    (use : Directed.seed m r b digit = some s) :
    Nonempty (SummitFront t s (C-d-e) (H+b.price) (fun i => W (d+i))) := by
  obtain ⟨q,face,value⟩ := p.pend.seed_ok step p.rest p.embed use
  have := p.rest
  have := step.left.len
  have := step.right.len
  refine ⟨⟨_,_,_,_,q,p.odd,by omega,?_,?_⟩⟩
  · intro i l h m
    rw [add_assoc]
    exact p.embed _ (by omega) (by omega) m
  intro k inner
  rw [face] at inner
  obtain ⟨f,h⟩ := p.collect inner
  exact ⟨f,by omega⟩

theorem run (p : SummitFront t r C H W) (step : FeedStep m b C d e W)
    (use : Directed.run m r b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (SummitFront t z (C-d-e) (H+b.price) (fun i => W (d+i))) := by
  rw [Directed.run] at use
  cases h : Directed.seed m r b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    obtain ⟨q⟩ := p.seed step h
    exact q.follow use cov

end SummitFront
end SquareFold.Directed

namespace SquareFold.Directed
open SquareHP
open Drawing (Initial Starts mode)
open Drawing.Opening (loss selection seed_slim)
open Replay (Feed Record total)

variable {w : Word} {t : Finset (Idx w)} {K C : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m digit code : ℕ} {r s z : Record} {b : Feed}

theorem start_front_up (p : Initial t z digit C K W) (a : PositiveTails b)
    (use : Replay.seed 3 Replay.start b digit = some z) :
    Nonempty (SummitFront t z C (b.price+K) W) := by
  have face : Drawing.valid z.face := by
    have := selection use
    unfold Drawing.valid
    omega
  have pos := root_positive a use
  have := p.room
  have := p.rest
  have pend : Pending z p.R p.A p.B _ :=
    ⟨face,.from_chain p.left pos.1,.from_chain p.right pos.2,by omega⟩
  refine ⟨⟨_,_,_,_,pend,p.inward,p.rest,p.embed,?_⟩⟩
  rintro k ⟨tail⟩
  obtain ⟨f,h⟩ := seed_slim t use p.pos p.odd pend.positive p.fits p.lo p.hi p.marks tail
  have := p.credit
  exact ⟨f,by omega⟩

theorem start_run_up (p : Starts t b C K W) (a : PositiveTails b)
    (use : run 3 Replay.start b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (SummitFront t z C (b.price+K) W) := by
  rw [run] at use
  cases h : seed 3 Replay.start b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    rw [seed,ite_eq_left rfl] at h
    obtain ⟨i⟩ := p h
    obtain ⟨q⟩ := start_front_up i a h
    exact q.follow use cov

theorem Layout.front_up (h : Layout t K bs C W) (q : Path bs m r) :
    Nonempty (SummitFront t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p a =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        start_run_up p (positive_tails a) use cov
  | @next bs C W b d e p step _ ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih prev
      rw [path_mode prev] at use
      have result := old.run step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.bound_up (h : Layout t K bs C W) :
    ∃ f : Slim w, total bs+K-loss C ≤ 2*(paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := Bank.closed h.legal
  obtain ⟨p⟩ := h.front_up q
  obtain ⟨f,a⟩ := p.finish
  exact ⟨f,by omega⟩

end SquareFold.Directed
