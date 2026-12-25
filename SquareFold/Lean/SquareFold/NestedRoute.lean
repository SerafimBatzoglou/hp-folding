module

public import SquareFold.NestedSpace

/-! A route is a sufficient condition expressed entirely in counts.
Induction on the route builds a nested chain of exactly its size. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)

inductive Route (x y : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Bool → Bool → ℕ → ℕ → ℕ → Prop
  | done {d outer i j} : Route x y G d outer i j 0
  | left {outer i l r j k s} (il : i < l) (lr : l ≤ r) (rj : r ≤ j)
      (length : j+1 = r+k) (supply : Space x y G i l outer (s != 0) k)
      (next : Route x y G false false l r s) : Route x y G true outer i j (k+s)
  | right {outer i l r j k s} (il : i ≤ l) (lr : l ≤ r) (rj : r < j)
      (length : l+1 = i+k) (supply : Space x y G r j (s != 0) outer k)
      (next : Route x y G true false l r s) : Route x y G false outer i j (k+s)

variable {w : Word} {b : Board w} {U V : Finset ℤ} {n i j l r k s : ℕ}
    {u : ℤ} {v : ℕ → ℤ} {G : ℕ → ℕ → ℕ} {d outer : Bool}

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem prepend_left (g : Grant U v n G) (hi : j ≤ n) (out : outer = false → j < i+n)
    (il : i < l) (lr : l ≤ r) (rj : r ≤ j) (len : j+1 = r+k)
    (supply : Space (loadAt U v) (closedAt U v n) G i l outer (s != 0) k)
    (next : Strand b false (v l) (v r) s) :
    Strand b true (v i) (v j) (k+s) := by
  have bound := p.available g il (by omega) supply
  have room := p.room (i := i) (by omega) hi outer out
  have e := p.le lr (by omega)
  have s1 := p.parity_start (i := i) (by omega)
  have s2 := p.parity_start (i := l) (by omega)
  have s3 := p.parity_start (i := r) (by omega)
  have s4 := p.parity_start hi
  refine Strand.prepend (d := true) next (p.band_row i l outer (s != 0))
    (p.wall_row rj hi (by omega)) (by omega) ?_ ?_ ?_ ?_
  · rw [p.wall_size rj hi]; omega
  · intro x a y c
    have := p.band_bounds (by omega) il a
    have := p.wall_bounds hi c
    split_ifs at * <;> omega
  · intro x a y c
    have := p.band_bounds (by omega) il a
    have := p.wall_bounds hi c
    simp only [Edge,ite_true,true_and,add_zero]
    split_ifs at * <;> omega
  intro pos x a y c m head
  have := p.band_bounds (by omega) il a
  have := p.wall_bounds hi c
  obtain ⟨dir,h⟩ := head
  simp only [Approach,dir,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,add_zero,false_implies,and_true,bne_iff_ne] at *
  omega

theorem prepend_right (g : Grant U v n G) (hi : j ≤ n) (out : outer = false → j < i+n)
    (il : i ≤ l) (lr : l ≤ r) (rj : r < j) (len : l+1 = i+k)
    (supply : Space (loadAt U v) (closedAt U v n) G r j (s != 0) outer k)
    (next : Strand b true (v l) (v r) s) :
    Strand b false (v i) (v j) (k+s) := by
  have bound := p.available g rj hi supply
  have room := p.room (i := i) (by omega) hi outer out
  have e := p.le lr (by omega)
  have s1 := p.parity_start (i := i) (by omega)
  have s2 := p.parity_start (i := l) (by omega)
  have s3 := p.parity_start (i := r) (by omega)
  have s4 := p.parity_start hi
  refine Strand.prepend (d := false) next (p.wall_row il (by omega) (by omega))
    (p.band_row r j (s != 0) outer) (by omega) ?_ ?_ ?_ ?_
  · rw [p.wall_size il (by omega)]; omega
  · intro x a y c
    have := p.band_bounds hi rj c
    have := p.wall_bounds (by omega) a
    split_ifs at * <;> omega
  · intro x a y c
    have := p.band_bounds hi rj c
    have := p.wall_bounds (by omega) a
    simp only [Edge,Bool.false_eq_true,ite_false,true_and,add_zero]
    split_ifs at * <;> omega
  intro pos x a y c m head
  have := p.band_bounds hi rj c
  have := p.wall_bounds (by omega) a
  obtain ⟨dir,h⟩ := head
  simp only [Approach,dir,Bool.not_false,Bool.false_eq_true,
    ite_true,add_zero,false_implies,and_true,bne_iff_ne] at *
  omega

theorem strand (g : Grant U v n G)
    (route : Route (loadAt U v) (closedAt U v n) G d outer i j k)
    (hi : j ≤ n) (out : outer = false → j < i+n) :
    Strand b d (v i) (v j) k := by
  induction route with
  | done => exact Strand.zero
  | left il lr rj len ok _ ih =>
    exact p.prepend_left g hi out il lr rj len ok (ih (by omega) (by omega))
  | right il lr rj len ok _ ih =>
    exact p.prepend_right g hi out il lr rj len ok (ih (by omega) (by omega))

theorem route_bound {top : ℕ} (z : Low b top) (g : Grant U v n G)
    (route : Route (loadAt U v) (closedAt U v n) G d true 0 n k) : k ≤ top :=
  z.bound (p.strand g route le_rfl (by simp)).size

end Indexed
end SquareFold.Swing.Arcs
