module

public import CubicHP.TipRoute

/-! A row may skip two intermediate secondary marks. Still count
the selected contacts at their original ranks in the five-term list. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave

structure Row where
  front : Elastic.Route
  rear : Elastic.Route
  skip : ℕ
  j : Edge
  k : Edge

namespace Row

def index (r : Row) (i : ℕ) := if i = 0 then 0 else i+r.skip
def thin (r : Row) (b : Clock) : Clock := fun i => b (r.index i)
def actual (r : Row) (j : Edge) : Edge := (j.1,r.index j.2)
def draw (r : Row) : Painter := fun a b o =>
  if o then line true r.rear (r.thin b) else line false r.front a

def contact (r : Row) (j : Edge) : Bool :=
  j.1 ≤ r.front.length && j.2 ≤ r.rear.length &&
  j.1 ≤ 2 && r.index j.2 ≤ 4 &&
  ((0 < j.1 && j.1 < 2) || (0 < r.index j.2 && r.index j.2 < 4)) &&
  decide (Adj (mark (dest false) r.front j.1) (mark (dest true) r.rear j.2))

def test (r : Row) : Bool :=
  check false r.front && check true r.rear &&
  splitTubes (region false r.front) (region true r.rear) &&
  r.front.length = 2 && r.index r.rear.length = 4 &&
  r.actual r.j ≠ r.actual r.k && r.contact r.j && r.contact r.k

def Fits (r : Row) (a b : Clock) :=
  Elastic.Fits a 0 (r.front.map Elastic.spec) ∧
    Elastic.Fits (r.thin b) 0 (r.rear.map Elastic.spec)

variable {a b : Clock} {r : Row} {j : Edge}

theorem found (u : Verified false r.front a) (v : Verified true r.rear (r.thin b))
    (c : r.contact j) : New a b (r.draw a b false) (r.draw a b true) (r.actual j) := by
  simp only [contact,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨l,m⟩,p⟩,q⟩,t⟩,e⟩ := c
  refine ⟨p,q,t,?_⟩
  change Adj (line false r.front a (a j.1)) (line true r.rear (r.thin b) (r.thin b j.2))
  rwa [u.at_mark l,v.at_mark m]

theorem works (ok : r.test) (f : r.Fits a b) (s : a 0 = 0) (t : b 0 = 0) :
    Pair a b (r.draw a b false) (r.draw a b true) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨u,v⟩,w⟩,l⟩,m⟩,d⟩,p⟩,q⟩ := ok
  have x : Verified false r.front a := ⟨u,s,f.1⟩
  have y : Verified true r.rear (r.thin b) := ⟨v,t,f.2⟩
  have e : r.thin b r.rear.length = b 4 := congrArg b m
  constructor
  · rw [← l]; exact x.path
  · rw [← e]; exact y.path
  · intro i hi j hj
    rw [← l] at hi
    rw [← e] at hj
    exact separate w (x.covered hi) (y.covered hj)
  exact ⟨_,_,d,found x y p,found x y q⟩

end Row
end CubicHP.Ratio.Double.Tip
