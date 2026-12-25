module

public import FccHP.CompiledBounds

/-! Rows of actual word indices on an absolute half-open interval.
A tag is read from both physical arm lengths in the word. -/
@[expose] public section
namespace FccHP
variable {bits k q M l r o e s t : ℕ} {pos : 0 < bits} {w : Word}
  {L : Alphabet q k M} {i : Idx w} {a b : Tag q}
open Alphabet

def HasArm (L : Alphabet q k M) (i : Idx w) (a : Tag q) :=
  ∃ x, L.Leg i x a

theorem HasArm.flip (g : HasArm L i a) : HasArm L i a.flip := by
  obtain ⟨_,h⟩ := g
  obtain ⟨_,t,_⟩ := h.opposite
  exact ⟨_,t⟩

theorem HasArm.unique (g : HasArm L i a) (p : HasArm L i b) :
    b = a ∨ b = a.flip := by
  obtain ⟨x,u⟩ := g
  obtain ⟨y,v⟩ := p
  rcases u.either v.attached with rfl|h
  · exact .inl (v.tag_unique u)
  · exact .inr (v.tag_unique h)

theorem HasArm.clock (g : HasArm (seven bits pos) i (calendar bits pos s))
    (p : HasArm (seven bits pos) i (calendar bits pos t))
    (ls : s < 108*bits) (lt : t < 108*bits) : s = t := by
  rcases g.unique p with h|h
  · have eq := congrArg (fun x => x.idx.val) h
    simp only [calendar,Nat.mod_eq_of_lt (show 2*s < period bits by unfold period; omega),
      Nat.mod_eq_of_lt (show 2*t < period bits by unfold period; omega)] at eq
    omega
  · exact Bool.noConfusion (show true = false from congrArg Tag.plus h)

def Alphabet.rows (L : Alphabet q k M) (tag : ℕ → Tag q) (w : Word) (o e s : ℕ) (i : Idx w) :=
  o ≤ i.val ∧ i.val < e ∧ Center i ∧ HasArm L i (tag s)

theorem Alphabet.rows_join {m : ℕ} {tag : ℕ → Tag q} (p : o ≤ m) (q' : m ≤ e) :
    L.rows tag w o e s i ↔ L.rows tag w o m s i ∨ L.rows tag w m e s i := by
  unfold rows
  by_cases a : i.val < m
  · have := Nat.not_le.mpr a
    simp only [a,this,show i.val < e by omega,true_and,false_and,or_false]
  · have := Nat.le_of_not_gt a
    simp only [a,this,show o ≤ i.val by omega,true_and,false_and,and_false,false_or]

end FccHP
