module

public import SquareFold.DirectedFront
public import SquareFold.DirectedBank

/-! From certified switch histories to paid contacts. No scoring
or folding assumption occurs in a layout. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP
open Drawing (Initial Starts mode)
open Drawing.Opening (loss selection seed_fold)
open Replay (Feed Record total)

variable {w : Word} {t : Finset (Idx w)} {K C : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m digit code : ℕ} {r s z : Record} {b : Feed}

def PositiveTails (b : Feed) : Prop :=
  (∀ i ∈ b.a.tail, 0 < i) ∧ (∀ i ∈ b.b.tail, 0 < i)

theorem positive_tails (a : b ∈ inputs 3) : PositiveTails b := by
  simp [inputs] at a
  rcases a with rfl|rfl|rfl|rfl <;> simp [PositiveTails,label]

theorem root_positive (p : PositiveTails b)
    (use : Replay.seed 3 Replay.start b digit = some z) :
    (∀ i ∈ z.a, 0 < i) ∧ (∀ i ∈ z.b, 0 < i) := by
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use
  all_goals subst z
  · exact p
  · exact ⟨by simp,p.2⟩
  exact ⟨p.1,by simp⟩

theorem start_front (p : Initial t z digit C K W) (a : PositiveTails b)
    (use : Replay.seed 3 Replay.start b digit = some z) :
    Nonempty (Front t z C (b.price+K) W) := by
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
  obtain ⟨f,h⟩ := seed_fold t use p.pos p.odd pend.positive p.fits p.lo p.hi p.marks tail
  have := p.credit
  exact ⟨f,by omega⟩

theorem start_run (p : Starts t b C K W) (a : PositiveTails b)
    (use : run 3 Replay.start b code = some s) (cov : Replay.covers s z = true) :
    Nonempty (Front t z C (b.price+K) W) := by
  rw [run] at use
  cases h : seed 3 Replay.start b (code%8) with
  | none => simp [h] at use
  | some mid =>
    rw [h,Option.bind_some] at use
    rw [seed,ite_eq_left rfl] at h
    obtain ⟨i⟩ := p h
    obtain ⟨q⟩ := start_front i a h
    exact q.follow use cov

inductive Layout {w : Word} (t : Finset (Idx w)) (K : ℤ) :
    List Feed → ℤ → (ℤ → Prop) → Prop where
  | first {b C W : _} (a : Starts t b C K W) (allowed : b ∈ inputs 3) : Layout t K [b] C W
  | next {bs C W b d e : _} (p : Layout t K bs C W) (q : FeedStep (mode bs) b C d e W)
      (allowed : b ∈ inputs (mode bs)) :
      Layout t K (b::bs) (C-d-e) (fun i => W (d+i))

theorem path_mode (q : Path bs m r) : m=mode bs := by cases q <;> rfl

theorem Layout.legal (h : Layout t K bs C W) : Legal bs (mode bs) := by
  induction h with
  | first _ a => exact .add .nil a
  | next _ _ a ih => exact .add ih a

theorem Layout.front (h : Layout t K bs C W) (q : Path bs m r) :
    Nonempty (Front t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p a =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        start_run p (positive_tails a) use cov
  | @next bs C W b d e p step _ ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih prev
      rw [path_mode prev] at use
      have result := old.run step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.bound (h : Layout t K bs C W) :
    ∃ f : Fold w, total bs+K-loss C ≤ 2*(paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := Bank.closed h.legal
  obtain ⟨p⟩ := h.front q
  obtain ⟨f,a⟩ := p.finish
  exact ⟨f,by omega⟩

end SquareFold.Directed
