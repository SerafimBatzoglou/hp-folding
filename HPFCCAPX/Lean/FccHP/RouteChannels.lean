module

public import FccHP.RouteRank

/-! Space outside the box, allocated simultaneously to all
spacer joins in the specified order. -/
@[expose] public section
namespace FccHP.Route
variable {k : ℕ} {i j : Fin k} {t : Fin k → Tip}
variable {B : ℤ} {p q : Fin k → Tip} {x : Site}

structure Ready (B : ℤ) (p q : Fin k → Tip) : Prop where
  large : 0 < B
  count : (k : ℤ) ≤ 10*B
  right : Function.Injective p
  left : Function.Injective q
  rightY : ∀ i, -30*B ≤ (p i).y ∧ (p i).y < 30*B
  leftY : ∀ i, -30*B ≤ (q i).y ∧ (q i).y < 30*B
  rightZ : ∀ i, -30*B ≤ (p i).z ∧ (p i).z < 30*B
  leftZ : ∀ i, -30*B ≤ (q i).z ∧ (q i).z < 30*B

def level (B : ℤ) (i : Fin k) := 40*B + i.val + 1

def channel (B : ℤ) (p q : Fin k → Tip) (i : Fin k) :=
  Zone (30*B) (40*B) (rank p i) (rank q i) (level B i) (p i) (q i)

namespace Ready
variable (a : Ready B p q)
include a

theorem separate (ne : i ≠ j) (one : channel B p q i x) (two : channel B p q j x) : False := by
  have big := a.large
  have hi (i) : (p i).y < 40*B := by have := a.rightY i; omega
  have lo (i) : (q i).y < 40*B := by have := a.leftY i; omega
  have r := rank_ne p ne
  have l := rank_ne q ne
  have ri := (rank_range p i).1
  have rj := (rank_range p j).1
  have li := (rank_range q i).1
  have lj := (rank_range q j).1
  rcases one with (ar|az)|al <;> rcases two with (br|bz)|bl
  · exact split_approaches a.right hi ne ar br
  · exact ar.miss_roof bz (hi i) (by simp [plane]; omega) (by simp [plane]; omega)
  · exact opposite ar bl (by omega) ri lj
  · exact br.miss_roof az (hi j) (by simp [plane]; omega) (by simp [plane]; omega)
  · have eq := az.1.symm.trans bz.1
    unfold level at eq
    omega
  · exact bl.miss_roof az (lo j) (by simp [plane]; omega) (by simp [plane]; omega)
  · exact opposite br al (by omega) rj li
  · exact al.miss_roof bz (lo i) (by simp [plane]; omega) (by simp [plane]; omega)
  · exact split_approaches a.left lo ne al bl

theorem connect (i : Fin k) {l : ℤ} (long : 1000*B ≤ l) :
    Connect ((p i).atPlane true (30*B)) ((q i).atPlane false (30*B)) l (channel B p q i) := by
  have big := a.large
  have cnt := a.count
  have ry := a.rightY i
  have ly := a.leftY i
  have rz := a.rightZ i
  have lz := a.leftZ i
  have ri := rank_range p i
  have li := rank_range q i
  exact span (by omega) ri.1 li.1 (by omega) (by omega) (by unfold level; omega)
    (by unfold level; omega) (by unfold cost level; omega)

omit a in
theorem exterior (m : channel B p q i x)
    (left : -30*B ≤ x.1) (right : x.1 ≤ 30*B) (below : x.2.1 ≤ 40*B) :
    x = (p i).atPlane true (30*B) ∨ x = (q i).atPlane false (30*B) := by
  have disj := Zone.exterior m (rank_range p i).1 (rank_range q i).1
  exact ((disj.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)

end Ready
end FccHP.Route
