module

public import HP3D.SixSplit

/-! Choose one regular panel per trimmed interval. Reverse the physical direction exactly when appropriate for the half and row parity. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

structure Scale (t : Sample) (B L P W w s : ℕ) : Prop where
  high : 2 ≤ t.n
  layout : L+2*P=B
  long : t.span ≤ L
  shifts : 2*t.span+4 ≤ s
  room : W+s ≤ w
  positive : 0 < W
  budget : w+t.n+7 ≤ W+P
  widths : ∀ i, i+L ≤ t.len → W ≤ Columns.span (t.partWord i L) ∧
    Columns.span (t.partWord i L)+s ≤ w
  dense : ∀ i, i+L ≤ t.len → ∀ rev, Parse.Dense t.span (orient rev (t.partWord i L))

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps}

theorem flip_part {u : Gaps} {l : Line} {x y : Gaps} {r : Bool}
    (h : Part (orient (f ^^ r) u) x l y) :
    ∃ a d, orient f u=a++orient r l.word++d := by
  have m := h.1
  cases r
  · exact ⟨x,y,by cases f <;> exact m⟩
  exact ⟨y.reverse,x.reverse,by cases f <;> simpa [orient] using congrArg List.reverse m⟩

theorem Scale.panel (h : Scale t B L P W w s) (p : Piece t f B b) (i : Fin t.n) :
    ∃ v : Panel t, Prepared v ∧ v.x=0 ∧ v.len=L ∧
      ∃ x y : Gaps, b=x++orient (dir t.n f i) v.line.word++y ∧
        i.val*B+P ≤ x.length ∧ x.length+v.line.word.length+P ≤ (i.val+1)*B := by
  have a := h.layout
  have d := h.room
  have := h.budget
  have u := p.length
  have m := Nat.mul_le_mul_right B i.isLt
  rw [Nat.succ_mul] at m
  obtain ⟨x,y,k,g,z,e⟩ := p.extract (s:=i.val*B+P) (L:=L) (by omega)
  have c := h.positive.trans_le (h.widths k g).1
  let r := dir t.n f i
  obtain ⟨v,l,j,q,o,t₀,t₁,w',done,_⟩ := Parse.panel g c (f ^^ r)
  have j' : Prepared v := by
    refine ⟨done,⟨l,j,?_⟩,?_⟩ <;> rw [input,o,t₀,t₁]
    · exact w'
    exact h.dense _ g _
  obtain ⟨a',d',b'⟩ := flip_part w'
  have z' := (Parse.oriented f (t.partWord k L)).2.2.trans (t.size_part g)
  rw [b',List.length_append,List.length_append,(Parse.oriented ..).2.2] at z'
  exact ⟨v,j',q,t₁,x++a',d'++y,by rw [e,b']; simp [r],by rw [List.length_append]; omega,
    by rw [List.length_append,add_mul,one_mul]; omega⟩

end Sweep
end

end Tiles

end HP3D.Profile.Runs
