module

public import SquareFold.DrawingOrigin
public import SquareFold.DrawingHistory

/-! One placement of the two initial heads and optional two-step
tails suffices for every decoder path. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Replay (Feed)
open Opening (Ready Bonus arcLength)

variable {w : Word} {t : Finset (Idx w)} {b : Feed} {C K : ℤ} {W : ℤ → Prop}
  {j : ℕ} {m : Bool}

theorem right_start (p : Base t b C K W) (y : b.b.tail=[2]) (digit : j=2 ∨ j=6) :
    Nonempty (Initial t ⟨b.a.tail,[],j,4-b.price⟩ j C K W) := by
  have eq : p.B=2 := by
    apply Chain.two (M := fun i => Present t (p.R+p.a) p.s (p.R-i))
    rw [← y]
    exact p.right
  have len : p.R-2+arcLength p.a j = p.R+p.a := by unfold arcLength; split <;> omega
  have := p.inward
  have := p.rest
  have a : Ready 0 p.a p.R (Present t (p.R+p.a) p.s) p.k := p.marks
  have endY : Present t (p.R+p.a) p.s (p.R-2) := by rw [← eq]; exact p.right.last
  refine ⟨⟨p.a,p.R-2,p.A,0,p.s,p.k,p.pos,p.odd,by omega,?_,p.lo,?_,?_,?_,?_,
    by omega,p.room,p.credit,?_⟩⟩
  all_goals rw [len]
  · exact p.fits
  · exact p.hi
  · rw [Ready,ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show p.R-2+2=p.R by omega,show p.R-2+3=p.R+1 by omega,
      show p.R-2+p.a+1=p.R+p.a-1 by omega]
    exact ⟨a.1,endY,a.2.1,a.2.2⟩
  · exact p.left
  · exact .nil (by simpa using endY)
  exact p.embed

theorem left_start (p : Base t b C K W) (x : b.a.tail=[2]) (digit : j=1 ∨ j=7) :
    Nonempty (Initial t ⟨[],b.b.tail,j,4-b.price⟩ j C K W) := by
  have eq : p.A=2 := by
    apply Chain.two (M := Present t (p.R+p.a) p.s)
    rw [← x]
    exact p.left
  have len : p.R-2+arcLength p.a j = p.R+p.a := by unfold arcLength; split <;> omega
  have := p.inward
  have := p.rest
  have := p.right.len
  have := p.room
  have := p.pos
  have hn : 2 < p.R+p.a := by omega
  have fit : (w.length:ℤ) ≤ p.R+p.a := p.fits
  have hi : p.s < p.R+p.a := p.hi
  let N := Present t (p.R+p.a) (rebase (p.R+p.a) p.s)
  have shift (i : ℤ) (lo : 0 ≤ i) (h : Present t (p.R+p.a) p.s (2+i)) : N i :=
    rebase_after fit hn p.lo hi lo h
  have a : Ready 0 p.a p.R (Present t (p.R+p.a) p.s) p.k := p.marks
  have start : N 0 := shift _ le_rfl (by rw [add_zero,← eq]; exact p.left.last)
  have last : N (p.R-2) := shift _ (by omega) (by rw [show 2+(p.R-2)=p.R by omega]; exact a.2.1)
  have old : N (p.R-2+p.a) := by
    have q := rebase_time fit hn p.lo hi a.1
    rw [ite_eq_left (by decide),show p.R+p.a+0-2=p.R-2+p.a by omega] at q
    exact q
  have bonus : Bonus p.a (p.R-2+1) (p.R-2+p.a-1) N p.k := by
    have h : Bonus p.a (p.R+1) (p.R+p.a-1) (Present t (p.R+p.a) p.s) p.k := a.2.2
    rcases h with h|⟨k,o,u,v⟩
    · exact Or.inl h
    exact Or.inr ⟨k,o,shift _ (by omega) (by rwa [show 2+(p.R-2+1)=p.R+1 by omega]),
      shift _ (by omega) (by rwa [show 2+(p.R-2+p.a-1)=p.R+p.a-1 by omega])⟩
  have sb := rebase_bounds hn p.lo hi
  refine ⟨⟨p.a,p.R-2,0,p.B,rebase (p.R+p.a) p.s,p.k,p.pos,p.odd,by omega,
    ?_,sb.1,?_,?_,?_,?_,by omega,p.room,p.credit,?_⟩⟩
  all_goals rw [len]
  · exact fit
  · exact sb.2
  · rw [Ready,ite_eq_right (by omega),ite_eq_left digit]
    exact ⟨start,last,old,bonus⟩
  · exact .nil start
  · refine p.right.map ?_
    intro i l u h
    apply shift _ (by omega)
    rwa [show 2+(p.R-2-i)=p.R-i by omega]
  intro i l u h
  rw [zero_add]
  apply shift i l
  rw [← eq]
  exact p.embed i l u h

theorem starts (p : Base t b C K W) (o : b ∈ Replay.inputs m 3) : Starts t b C K W := by
  intro digit z use
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use <;> subst z
  · subst digit
    exact ⟨p⟩
  · rename_i h
    exact left_start p ((initial_short o).1 h.1) h.2
  rename_i h
  exact right_start p ((initial_short o).2 h.1) h.2

theorem begin_layout (p : Base t b C K W) (o : b ∈ Replay.inputs m 3) :
    Layout t K [b] C W := .first (starts p o)

end SquareFold.Drawing
