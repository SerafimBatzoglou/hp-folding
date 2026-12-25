module

public import SquareFold.DirectedSeed
public import SquareFold.DrawingHistory

/-! A partial drawing records the as yet unoffered interval C,
measured between the last two sites ever offered. This common
interval does not depend on the chosen moves. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP
open Drawing (Stack Pass)
open Replay (Feed Record)
open Drawing.Opening (loss)

structure Front {w : Word} (t : Finset (Idx w)) (z : Record) (C H : ℤ) (W : ℤ → Prop) where
  R : ℤ
  A : ℤ
  B : ℤ
  M : ℤ → Prop
  pend : Pending z R A B M
  odd : R%2=1
  rest : C=R-A-B
  embed : ∀ i, 0 ≤ i → i ≤ C → W i → M (A+i)
  collect : ∀ {k}, Nonempty (Stack z.face R M k) →
    ∃ f : Fold w, z.value + H - loss R + 2*k ≤ 2*(paid f t:ℤ)

namespace Front
variable {w : Word} {t : Finset (Idx w)} {r s z : Record} {C H d e : ℤ}
  {W : ℤ → Prop} {b : Feed} {m n code digit : ℕ}

theorem finish (p : Front t z C H W) :
    ∃ f : Fold w, z.value+H-loss C ≤ 2*(paid f t:ℤ) := by
  obtain ⟨f,q⟩ := p.collect (k := 0) ⟨.stop p.pend.positive p.odd⟩
  have := p.pend.left.len
  have := p.pend.right.len
  have := p.rest
  have := p.pend.room
  refine ⟨f,?_⟩
  unfold loss at q ⊢
  split_ifs at q ⊢ <;> omega

theorem follow (p : Front t r C H W) (use : Directed.follow n r code = some s)
    (cov : Replay.covers s z = true) : Nonempty (Front t z C H W) := by
  obtain ⟨u,v,pass,q⟩ := p.pend.follow_ok use
  have next := pass.trans (Pass.cover q.positive cov)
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

theorem seed (p : Front t r C H W) (step : FeedStep m b C d e W)
    (use : Directed.seed m r b digit = some s) :
    Nonempty (Front t s (C-d-e) (H+b.price) (fun i => W (d+i))) := by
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

theorem run (p : Front t r C H W) (step : FeedStep m b C d e W)
    (use : Directed.run m r b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (Front t z (C-d-e) (H+b.price) (fun i => W (d+i))) := by
  rw [Directed.run] at use
  cases h : Directed.seed m r b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    obtain ⟨q⟩ := p.seed step h
    exact q.follow use cov

end Front
end SquareFold.Directed
