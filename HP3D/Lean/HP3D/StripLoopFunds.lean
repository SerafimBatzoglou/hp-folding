module

public import HP3D.StripLoop

/-! Repeatable profile-independent cuts on the 22-flag and 40-flag loops. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train
open Detour.Library.Dense

variable {M Z i : ℕ} {a b : Credit} {u t : Flags} {x y : ℤ}

theorem Fund.lower (g : Fund M Z a b u x) (e : y ≤ x) : Fund M Z a b u y := by
  intro j r h
  obtain ⟨k,s,w,l,d,p⟩ := g j r h
  exact ⟨k,s,w,l,d,by omega⟩

theorem Fund.repeat (g : Fund M Z a a u x) (n : ℕ) :
    Fund M Z a a (List.replicate (n+1) u).flatten (((n:ℤ)+1)*x) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact (g.join ih).lower (by push_cast; ring_nf; exact le_rfl)

theorem fit_zero (n m : ℕ) : Six.fits m (zeros n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [zeros_succ,Six.fits,ih]

theorem short_cut {f g : Flags} {p q : Bool} (m : 384 ≤ M)
    (l : f.length=10) (k : g.length=10) (h : Six.fits 30 f) (d : Six.fits 15 g) :
    Fund M Z (wallet 804 false) (wallet 804 false) ((f++[p])++(g++[q])) 20800 :=
  (row_paid false p short_loop.1 l h m).join (row_paid false q short_loop.2 k d m)

theorem zero22 (m : 384 ≤ M) :
    Fund M Z (wallet 804 false) (wallet 804 false) (zeros 22) (944*22+32) :=
  short_cut (f:=zeros 10) (g:=zeros 10) (p:=false) (q:=false)
    m (length_zeros _) (length_zeros _) (fit_zero ..) (fit_zero ..)

theorem zero40 (m : 384 ≤ M) :
    Fund M Z (wallet 857 false) (wallet 857 false) (zeros 40) (944*40+1440) :=
  (row_paid false false long_loop.1 (length_zeros 19) (fit_zero ..) m).join
    (row_paid false false long_loop.2 (length_zeros 19) (fit_zero ..) m)

theorem base_steep (u t : Flags) :
    bill .steep (u++t)-bill .steep t ≤ 944*(u.length:ℤ) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append,bill,List.length_cons]
    cases x
    · rw [steep_zero]; omega
    rw [one_after,Kind.base,Kind.gap]
    split <;> omega

theorem base_plain (u t : Flags) :
    basic (u++t)-basic t ≤ 920*(u.length:ℤ) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append,List.length_cons]
    cases x
    · rw [basic]; omega
    rw [basic,one_after,Kind.base,Kind.gap]
    split <;> omega

theorem short_both {f g : Flags} (p q : Bool) (t : Flags) (m : 384 ≤ M)
    (l : f.length=10) (k : g.length=10) (h : Six.fits 30 f) (d : Six.fits 15 g) :
    let a := wallet 804 false
    let u := (f++[p])++(g++[q])
    Fund M Z a a u (max (bill .steep (u++t)-bill .steep t)
      (basic (u++t)-basic t)+32) := by
  dsimp only
  apply (short_cut m l k h d).lower
  have s := base_steep ((f++[p])++(g++[q])) t
  have r := base_plain ((f++[p])++(g++[q])) t
  simp only [List.length_append,List.length_cons,List.length_nil,l,k] at r s
  omega

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
