module

public import HP3D.ColumnCuts

/-! Control the number of successful starts before a cut in column coordinates, for either orientation of a pair or a triple. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

structure Mask (k : ℕ) where
  signal : ℕ → List Bool
  len : ∀ m, (signal m).length = width m
  on : ∀ m, (signal m).countP id = width m - (k+1)

variable {k : ℕ}

def Mask.word (p : Mask k) (a : Gaps) := (sizes 1 a).flatMap p.signal

theorem Mask.size (p : Mask k) (l : List ℕ) : (l.flatMap p.signal).length = emitted l := by
  simp [List.length_flatMap,emitted,p.len]

theorem Mask.total (p : Mask k) (l : List ℕ) : (l.flatMap p.signal).countP id = slots k l := by
  unfold slots
  induction l with
  | nil => simp
  | cons m l ih => simp [p.on,ih]

theorem Mask.at_run (p : Mask k) (x y : ℕ) :
    width x - (k+1) ≤ ((p.signal (x+y)).take (width x)).countP id ∧
    ((p.signal (x+y)).take (width x)).countP id ≤ width x := by
  have a := congrArg (List.countP id) (List.take_append_drop (width x) (p.signal (x+y)))
  have b := List.countP_le_length (p:=id) (l:=(p.signal (x+y)).drop (width x))
  have c := List.countP_le_length (p:=id) (l:=(p.signal (x+y)).take (width x))
  rw [List.countP_append,p.on] at a
  rw [List.length_drop,p.len] at b
  rw [List.length_take,p.len] at c
  have := increasing x (x+y) (by omega)
  omega

theorem Mask.at_boundary (p : Mask k) (a b : Gaps) :
    good k a ≤ ((p.word (a++b)).take (span a)).countP id ∧
    ((p.word (a++b)).take (span a)).countP id ≤ good k a+k+1 := by
  obtain ⟨u,v,x,y,_,j,_,e⟩ := splice a b
  have l : span a = (u.flatMap p.signal).length + width x := by
    rw [p.size,span,j]; simp [emitted]
  have b' : good k a = slots k u + (width x-(k+1)) := by rw [good,j]; simp [slots]
  rw [l,b',word,e,List.flatMap_append,List.flatMap_cons,List.take_add,
    List.take_left,List.drop_left,List.take_append_of_le_length,List.countP_append,p.total]
  · have := p.at_run x y
    omega
  rw [p.len]
  exact increasing _ _ (by omega)

theorem Mask.approx (p : Mask k) (a b : Gaps) (i : ℕ)
    (h : i ≤ span a) (d : span a ≤ i+1) :
    good k a ≤ ((p.word (a++b)).take i).countP id + 1 ∧
    ((p.word (a++b)).take i).countP id ≤ good k a+k+1 := by
  have e := p.at_boundary a b
  rcases h.eq_or_lt with e'|e'
  · rw [e']; omega
  have t : span a = i+1 := by omega
  have f := List.countP_le_length (p:=id) (l:=((p.word (a++b)).drop i).take 1)
  rw [List.length_take] at f
  rw [t,List.take_add,List.countP_append] at e
  omega

end Columns

end
end HP3D.Profile.Runs
