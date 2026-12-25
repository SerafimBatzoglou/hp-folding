module

public import SquareHP.Barrier
public import SquareHP.CutField

/-! Equality of the local field along a path of faces avoiding the
    separating walk. Every face adjacency is across a unit edge. -/
@[expose] public section
namespace SquareHP
open Flux

theorem twin_faces {p q : Site} (h : Adj p q) :
    ∃ x y, Adj x y ∧ left x y = p ∧ left y x = q := by
  have v (z : Site) : Adj z (north z) ∧ left z (north z) = west z ∧ left (north z) z = z := by
    simp [Adj,dirs,north,left,west,Prod.ext_iff]
  have u (z : Site) : Adj z (east z) ∧ left z (east z) = z ∧ left (east z) z = south z := by
    simp [Adj,dirs,east,left,south,Prod.ext_iff]
  rcases unit_cases h with a|a|a|a
  · exact ⟨q,north q,(v q).1,(v q).2.1.trans (by ext <;> simp only [west] <;> omega),
      (v q).2.2⟩
  · exact ⟨north p,p,adj_symm (v p).1,(v p).2.2,
      (v p).2.1.trans (by ext <;> simp only [west] <;> omega)⟩
  · exact ⟨east q,q,adj_symm (u q).1,
      (u q).2.2.trans (by ext <;> simp only [south] <;> omega),(u q).2.1⟩
  · exact ⟨p,east p,(u p).1,(u p).2.1,
      (u p).2.2.trans (by ext <;> simp only [south] <;> omega)⟩

namespace Fold
variable {w : Word} {f : Fold w} {o : Site} {r : ℤ} {a b : ℕ} {F : Site → ℤ}
  (C : f.Crossing o r a b F)
include C

theorem Crossing.zero {x y : Site} (h : Adj x y) (u : FaceArea o r (left x y))
    (v : FaceArea o r (left y x))
    (miss : ∀ t, a ≤ t → t < b → toll (f.atTime t) (f.atTime (t+1)) x y = 0) :
    F (left x y) = F (left y x) := by
  have z := Finset.sum_range_add_sum_Ico
    (fun t => toll (f.atTime t) (f.atTime (t+1)) x y) C.lt.le
  rw [Finset.sum_eq_zero (s := Finset.Ico a b) (fun t m =>
    miss t (Finset.mem_Ico.mp m).1 (Finset.mem_Ico.mp m).2),add_zero] at z
  rw [← sub_eq_zero,← jump,C.read _ _ h u v]
  exact sub_eq_zero.mpr z.symm

theorem Crossing.path {T : Set Site} (safe : f.Avoids T a b) {p q : Site}
    (D : Reach (fun z => z ∈ T ∧ FaceArea o r z) p q) : F p = F q := by
  apply D.const
  intro x y u v h
  obtain ⟨i,j,e,rfl,rfl⟩ := twin_faces h
  apply C.zero e u.2 v.2
  intro t l g
  have d : ¬(f.atTime t = i ∧ f.atTime (t+1) = j) := by
    rintro ⟨rfl,rfl⟩
    exact safe t l g u.1 v.1
  have k : ¬(f.atTime (t+1) = i ∧ f.atTime t = j) := by
    rintro ⟨rfl,rfl⟩
    exact safe t l g v.1 u.1
  simp [toll,d,k]

end Fold
end SquareHP
