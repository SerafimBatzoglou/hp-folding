module

public import FccHP.MatchBound

/-! Read a fixed signed arm at each occurrence of its type.
Entries give the absolute middle and P-tip indices in word order. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

def Alphabet.visitSize (L : Alphabet q k M) (a : Tag q) :=
  2*L.half a.flip+1+2*L.half a

theorem Alphabet.visitSize_eq (L : Alphabet q k M) (a : Tag q) :
    L.visitSize a = (L.visit a).length := (L.visit_length a).symm

def Alphabet.ports (L : Alphabet q k M) (t : Tag q) : ℕ → List (Tag q) → List (ℕ × ℕ)
  | _, [] => []
  | o, a::xs =>
    let mid := o+2*L.half a.flip
    let next := o+L.visitSize a
    let tail := L.ports t next xs
    if t = a.flip then (mid,o) :: tail
    else if t = a then (mid,next-1) :: tail else tail

def Hit (L : Alphabet q k M) (t : Tag q) (w : Word) (o e : ℕ) (v : ℕ × ℕ) :=
  ∃ i : Idx w, i.val = v.1 ∧ o ≤ i.val ∧ i.val < e ∧ Center i ∧ L.Port i t v.2

theorem VisitAt.hit (h : VisitAt w L o a) :
    Hit L t w o (o+(L.visit a).length) v ↔
      v.1 = o+2*L.half a.flip ∧
        ((t = a.flip ∧ v.2 = o) ∨ (t = a ∧ v.2 = o+(L.visit a).length-1)) := by
  constructor
  · rintro ⟨i,eq,lo,hi,mid,p,leg,tip⟩
    have same := (h.inspect lo hi).2.mp mid
    subst i
    refine ⟨eq.symm,?_⟩
    rcases h.classify leg with ⟨e,left⟩|⟨e,right⟩
    · exact .inl ⟨e,tip.symm.trans left⟩
    · exact .inr ⟨e,by omega⟩
  · rintro ⟨eq,p⟩
    refine ⟨h.mid,eq.symm,h.mid_between.1,h.mid_between.2,h.center,?_⟩
    obtain ⟨x,y,first,last,l,r⟩ := h.legs
    rcases p with ⟨rfl,e⟩|⟨rfl,e⟩
    · exact ⟨x,first,l.trans e.symm⟩
    · exact ⟨y,last,by omega⟩

end FccHP
