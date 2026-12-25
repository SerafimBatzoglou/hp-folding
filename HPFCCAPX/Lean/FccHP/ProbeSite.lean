module

public import FccHP.PortRows

/-! From the four observed tips compute the predicted location
of the first P tip across the gap. The first high tip is unused. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

namespace Fold
variable {f : Fold w} {X Y Z : Site} {b : Tag q} {A B C D E : Idx w}

def coord (f : Fold w) (u : ℕ) : Site :=
  if h : u < w.length then f.pos ⟨u,h⟩ else 0

@[simp] theorem coord_val (f : Fold w) (i : Idx w) : f.coord i.val = f.pos i := by
  simp [coord]

theorem TipAt.read (h : f.TipAt L i a X) (p : L.Port i a n) : f.coord n = X := by
  obtain ⟨b,g,rfl⟩ := h
  rw [p.unique (show L.Port i a b.start.val from ⟨b,g,rfl⟩),coord_val]

def predict (points : ℕ → Site) (L : Alphabet q k M) (a b : Tag q) (o : ℕ)
    (xs : List (Tag q)) : Option Site :=
  match L.ports a o xs, L.ports b o xs with
  | [(_,i)], [_,(_,x),(_,y)] => some (points i + (points y - points x))
  | _,_ => none

theorem TurnProbe.predict (h : f.TurnProbe L b A B C D E)
    (edge : L.Connects i a A b) (mid : Center i)
    (text : Enclosed w o (L.strand xs))
    (low : ∀ x, PortRow L a w o (o+(L.strand xs).length) x ↔ x = i)
    (high : ∀ x, PortRow L b w o (o+(L.strand xs).length) x ↔ x = A ∨ x = B ∨ x = C)
    (ab : A.val < B.val) (bc : B.val < C.val) :
    ∃ Z, Fold.predict f.coord L a b o xs = some Z ∧ f.TipAt L D a Z := by
  obtain ⟨i',a',O,X,Y,mi,_,_,g,_,_,tip,tx,ty,target,_⟩ := h
  obtain ⟨rfl,rfl⟩ := g.unique edge.symm mi mid
  obtain ⟨n,p⟩ := ((low _).mpr rfl).2.2.2.port
  obtain ⟨u,r⟩ := ((high _).mpr (.inl rfl)).2.2.2.port
  obtain ⟨v,s⟩ := ((high _).mpr (.inr (.inl rfl))).2.2.2.port
  obtain ⟨l,t⟩ := ((high _).mpr (.inr (.inr rfl))).2.2.2.port
  refine ⟨_,?_,target⟩
  rw [Fold.predict,text.port_one low p,text.port_three high ab bc r s t]
  change some (f.coord n + (f.coord l - f.coord v)) = _
  rw [tip.read p,ty.read t,tx.read s]

end Fold
end FccHP
