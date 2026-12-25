module

public import SquareHP.Flux
public import SquareHP.Parity

/-! The two diagonals of a unit square cannot be joined by disjoint square-grid
    paths. The argument uses an integer potential, without a Jordan curve axiom. -/
@[expose] public section
namespace SquareHP
namespace Flux

def close (p z : Site) : ℤ := if z.1 ≤ p.1 ∧ z.2 = p.2 then 1 else 0

theorem close_east {p z : Site} (hz : z ≠ p) : close p z = close p (east z) := by
  simp only [ne_eq, Prod.ext_iff] at hz
  simp only [close, east]
  split_ifs <;> omega

theorem close_north {p z : Site} (hz : north z ≠ p) :
    close p z - close p (north z) = ray z (north (east p)) - ray z p := by
  simp only [north, ne_eq, Prod.ext_iff] at hz
  simp only [close, east, north, ray]
  split_ifs <;> omega

theorem diagonal {U V : Site → Prop} {p : Site}
    (a : Reach U p (north (east p))) (b : Reach V (east p) (north p))
    (dis : ∀ z, U z → V z → False) : False := by
  obtain ⟨F,h⟩ := exists_field a
  have off : ∀ z, V z → ¬ U z := fun z v u => dis z u v
  have other : ∀ z, V z → z ≠ p := by
    intro z vz e
    subst z
    exact dis p a.symm.last vz
  have same := b.const (fun z => F z - close p z)
    (along (by
      intro z vz ve
      rw [h.horizontal z (off _ ve), close_east (other _ vz)])
      (by
        intro z _ vn
        have e := h.vertical z (off _ vn)
        have t := close_north (other _ vn)
        omega))
  have e := h.horizontal p (off _ b.symm.last)
  have n := h.vertical p (off _ b.last)
  have gap : ray p (north (east p)) - ray p p = 1 := by simp [ray, north, east]
  have one : close p (east p) = 0 := by simp [close, east]
  have two : close p (north p) = 0 := by simp [close, north]
  omega

end Flux

/-- The hydrophobic positions on each side of a cut have a constant parity
    and the two parities differ. P positions have no restriction. -/
def SplitAt (w : Word) (k : ℕ) : Prop :=
  ∀ i ∈ hs w, ∀ j ∈ hs w,
    (i.val < k ↔ j.val < k) ↔ i.val % 2 = j.val % 2

namespace Fold
open Flux
variable {w : Word} (f : Fold w) {i j : Idx w} {k : ℕ}

def portion (k : ℕ) (i : Idx w) (z : Site) :=
  ∃ r : Idx w, (r.val < k ↔ i.val < k) ∧ f.pos r = z

theorem portion_forward (h : i.val ≤ j.val) (e : i.val < k ↔ j.val < k) :
    Reach (f.portion k i) (f.pos i) (f.pos j) := by
  induction eq : j.val generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst j
    exact .here ⟨i,Iff.rfl,rfl⟩
  | succ n ih =>
    by_cases hj : i = j
    · subst j
      exact .here ⟨i,Iff.rfl,rfl⟩
    have ne := mt Fin.ext hj
    let r : Idx w := ⟨n,by omega⟩
    have rv : r.val = n := rfl
    exact (ih (j := r) (by omega) (by omega) rv).step
      (f.step _ _ (by omega)) ⟨j,e.symm,rfl⟩

theorem portion_path (e : i.val < k ↔ j.val < k) :
    Reach (f.portion k i) (f.pos i) (f.pos j) := by
  rcases le_total i.val j.val with h|h
  · exact f.portion_forward h e
  · have same : f.portion k i = f.portion k j := by
      funext z
      simp only [portion, e]
    rw [same]
    exact (f.portion_forward h e.symm).symm

theorem no_square (split : SplitAt w k) (p : Site)
    (h₀ : f.Occupied p) (h₁ : f.Occupied (east p))
    (h₂ : f.Occupied (north p)) (h₃ : f.Occupied (north (east p))) : False := by
  obtain ⟨i,hi,ei⟩ := h₀
  obtain ⟨j,hj,ej⟩ := h₁
  obtain ⟨r,hr,er⟩ := h₂
  obtain ⟨t,ht,et⟩ := h₃
  have a := f.portion_path ((split i hi t ht).mpr ((f.parity i t).mp (by
    rw [ei,et]
    simp only [level,east,north]
    omega)))
  have b := f.portion_path ((split j hj r hr).mpr ((f.parity j r).mp (by
    rw [ej,er]
    simp only [level,east,north]
    omega)))
  rw [ei, et] at a
  rw [ej, er] at b
  apply diagonal a b
  rintro z ⟨l,hl,el⟩ ⟨s,hs',es⟩
  have ls := f.unique (el.trans es.symm)
  subst s
  have same := (split i hi j hj).mp (hl.symm.trans hs')
  have eq := (f.parity i j).mpr same
  rw [ei,ej] at eq
  simp only [level,east] at eq
  omega

end Fold
end SquareHP
