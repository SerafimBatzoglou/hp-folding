module

public import SquareHP.MobileBounds
public import SquareHP.ReadAxis

/-! Recover the signed coordinate permutation from three observable sites.
    Signs refer to coordinates before swapping, as in Chart.map. -/
@[expose] public section
namespace SquareHP.Wall.Chart

def read (p q u : Site) : Chart :=
  if max (q.1-p.1) (p.1-q.1) ≥ max (q.2-p.2) (p.2-q.2) then
    ⟨p,(decide (q.1 < p.1),decide (p.2 < u.2)),false⟩
  else ⟨p,(decide (p.1 < u.1),decide (q.2 < p.2)),true⟩

variable (A : Chart)

theorem read_eq {p q u : Site}
    (axis : max ((A.map q).2-(A.map p).2) ((A.map p).2-(A.map q).2) <
      (A.map q).1-(A.map p).1)
    (up : (A.map p).2 < (A.map u).2) : read p q u = { A with origin := p } := by
  obtain ⟨o,⟨i,j⟩,k⟩ := A
  cases k <;> cases i <;> cases j <;>
    simp [map,inward,read] at axis up ⊢ <;> split <;> first | omega | (simp; omega)

theorem rebase (p x : Site) :
    ({ A with origin := p } : Chart).map x =
      ((A.map x).1-(A.map p).1,(A.map x).2-(A.map p).2) := by
  simp only [map,inward,Prod.ext_iff]
  split_ifs <;> simp only <;> omega

def faceForward (r : Bool) : Chart :=
  if r then
    if A.swap then { A with sign := (A.sign.1,!A.sign.2) }
    else { A with sign := (!A.sign.1,A.sign.2) }
  else A

theorem forward_map (r : Bool) (x : Site) :
    (A.faceForward r).map x = (inward r (A.map x).1,(A.map x).2) := by
  obtain ⟨o,⟨i,j⟩,k⟩ := A
  cases r <;> cases k <;> cases i <;> cases j <;> simp [map,inward,faceForward]

def locate (Z : ℤ) (x : Site) := ((A.map x).1+900*Z,(A.map x).2)

theorem locate_sup (Z : ℤ) (x y : Site) :
    supDist (A.locate Z x) (A.locate Z y) = supDist x y := by
  rw [← A.sup x y]
  simp [locate,supDist]

end SquareHP.Wall.Chart
