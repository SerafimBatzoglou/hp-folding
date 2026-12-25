module

public import SquareHP.Fan

/-! Realize both fans with fixed cost and no longitudinal overlap.
    The return fan moves the inner pair first. -/
@[expose] public section
namespace SquareHP.Draw
open Climb

theorem Climb.glue {x y z w t : ℤ} {h n k m H N : ℕ} {S : Site → Prop}
    (a : Climb x y z h n S) (b : Climb z t w k m S)
    (e : y+h = t) (f : h+k = H) (g : n+m = N) : Climb x y w H N S := by
  subst t H N
  exact a.join b

variable {q : ℕ} (d : ℕ) (i : ℤ)

theorem enter (hq : 100 ≤ q) :
    Climb i 0 (wide d i) q (q+overhead d i) (channel q d i) := by
  have a := rise (S := channel q d i) i 0 10 (by
    intro y lo hi
    simp only [channel,Between]
    rw [ite_eq_left (by omega)]
    omega)
  have b := shift (S := channel q d i) (a := i) (b := half d i) (y := 10)
    (show 0 < 10 by decide) (by
      intro x y lo hi h
      simp only [channel]
      rw [ite_eq_left (by omega)]
      exact h)
  have c := shift (S := channel q d i) (a := half d i) (b := wide d i) (y := 20)
    (show 0 < q-20 by omega) (by
      intro x y lo hi h
      simp only [channel]
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact h)
  have u := a.join b
  exact u.glue c (by omega) (by omega) (by unfold overhead; omega)

theorem leave (hq : 100 ≤ q) :
    Climb (wide d i) (3*(q:ℤ)) i q (q+overhead d i) (channel q d i) := by
  have a := rise (S := channel q d i) (wide d i) (3*(q:ℤ)) (q-20) (by
    intro y lo hi
    simp only [channel,Between]
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    omega)
  have b := shift (S := channel q d i) (a := wide d i) (b := half d i) (y := 4*(q:ℤ)-20)
    (show 0 < 10 by decide) (by
      intro x y lo hi h
      simp only [channel]
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact Or.symm h)
  have c := shift (S := channel q d i) (a := half d i) (b := i) (y := 4*(q:ℤ)-10)
    (show 0 < 10 by decide) (by
      intro x y lo hi h
      simp only [channel]
      rw [ite_eq_left (by omega)]
      exact Or.symm h)
  have v := b.glue c (by omega) rfl rfl
  exact a.glue v (by omega) (by omega) (by unfold overhead; omega)

theorem fan_path {k : ℕ} (hq : 100 ≤ q) (cap : k ≤ q*d) :
    Climb i 0 i (4*q) (4*q+2*overhead d i+2*k) (channel q d i) := by
  have a := enter d i hq
  have b := pack (S := channel q d i) (x := wide d i) (y := q) cap (by
    intro x y lo hi l r
    simp only [channel]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨l,r⟩)
  have c := leave d i hq
  rw [← zero_add (q:ℤ)] at b
  exact (a.join b).glue c (by omega) (by omega) (by omega)

end SquareHP.Draw
