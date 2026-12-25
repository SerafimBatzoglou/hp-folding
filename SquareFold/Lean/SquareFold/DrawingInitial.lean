module

public import SquareFold.DrawingFront

/-! The initial placement obligation consists only of positions
and labels on the padded circle. No assumption on the score or
existence of any physical walk is made here. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Replay (Feed Record)
open Opening (Ready arcLength loss)

structure Initial {w : Word} (t : Finset (Idx w)) (z : Record) (digit : ℕ)
    (C K : ℤ) (W : ℤ → Prop) where
  a : ℤ
  R : ℤ
  A : ℤ
  B : ℤ
  s : ℤ
  k : ℕ
  pos : 0 < a
  odd : a%2=1
  inward : R%2=1
  fits : (w.length:ℤ) ≤ R+arcLength a digit
  lo : 0 ≤ s
  hi : s < R+arcLength a digit
  marks : Ready digit a R (Present t (R+arcLength a digit) s) k
  left : Chain z.a A (Present t (R+arcLength a digit) s)
  right : Chain z.b B (fun i => Present t (R+arcLength a digit) s (R-i))
  rest : C=R-A-B
  room : 0 < C
  credit : K ≤ 2*k-loss a
  embed : ∀ i, 0 ≤ i → i ≤ C → W i → Present t (R+arcLength a digit) s (A+i)

variable {w : Word} {t : Finset (Idx w)} {z s : Record} {C K : ℤ}
  {W : ℤ → Prop} {b : Feed} {digit code : ℕ}

def Starts {w : Word} (t : Finset (Idx w)) (b : Feed) (C K : ℤ) (W : ℤ → Prop) :=
  ∀ {digit z}, Replay.seed 3 Replay.start b digit = some z →
    Nonempty (Initial t z digit C K W)

theorem initial_order (fo : Offered b) (use : Replay.seed 3 Replay.start b digit = some z) :
    valid z.face ∧ Aligned z := by
  have ok : valid z.face := by
    have := Opening.selection use
    unfold valid
    omega
  refine ⟨ok,?_⟩
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use
  all_goals subst z
  · exact ⟨fo.a.tail.tail,fo.bEven.tail.tail⟩
  · exact ⟨by simp [EvenList],fo.bEven.tail.tail⟩
  exact ⟨fo.a.tail.tail,by simp [EvenList]⟩

theorem Initial.front (p : Initial t z digit C K W)
    (fo : Offered b) (use : Replay.seed 3 Replay.start b digit = some z) :
    Nonempty (Front t z C (b.price+K) W) := by
  obtain ⟨face,order⟩ := initial_order fo use
  have := p.room
  have := p.rest
  have pend : Pending z p.R p.A p.B (Present t (p.R+arcLength p.a digit) p.s) :=
    ⟨face,p.left,p.right,by omega⟩
  refine ⟨⟨_,_,_,_,pend,order,p.inward,p.rest,p.embed,?_⟩⟩
  rintro k ⟨tail⟩
  obtain ⟨f,h⟩ := Opening.seed_fold t use p.pos p.odd pend.positive
    p.fits p.lo p.hi p.marks tail
  have := p.credit
  exact ⟨f,by omega⟩

theorem Starts.run (p : Starts t b C K W) (fo : Offered b)
    (use : Replay.run 3 Replay.start b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (Front t z C (b.price+K) W) := by
  rw [Replay.run] at use
  cases h : Replay.seed 3 Replay.start b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    obtain ⟨i⟩ := p h
    obtain ⟨q⟩ := i.front fo h
    exact q.follow use cov

end SquareFold.Drawing
