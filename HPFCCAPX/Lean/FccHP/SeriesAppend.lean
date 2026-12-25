module

public import FccHP.SeriesBind

/-! A word is specified by its length and a zero-extended bit query. Shifting a query never reads before a component begins. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {f g : S → ℕ}

theorem Num.le (p : Num C b f) (q : Num C c g) :
    Num C (max b (max c 1+1)) (fun s => flag (f s ≤ g s)) := by
  apply (p.lt (q.add (const C 1))).congr
  intro s
  exact if_congr Nat.lt_succ_iff rfl rfl

theorem past (u : Data) (i : ℕ) (h : u.length ≤ i) : cell u i = 0 := by
  simp [cell,List.getElem?_eq_none h]

theorem append_cell (u a : Data) (i : ℕ) :
    cell (u++a) i = cell u i + cell a (i-u.length)*flag (u.length ≤ i) := by
  by_cases h : u.length ≤ i
  · rw [past u i h]
    simp [cell,List.getElem?_append_right h,flag,h]
  simp [cell,List.getElem?_append_left (lt_of_not_ge h),flag,h]

/-- 50 reserves space for absolute positions and shifts. This connects to the
    fixed register layout of Stream.Spec. -/
structure Word (C : Context S) (l b : ℕ) (f : S → Data) : Prop where
  size : Num C l (fun s => (f s).length)
  atPos : ∀ p, Num C 50 p → Num C b (fun s => cell (f s) (p s))

namespace Word
variable {u a : S → Data}

theorem widen (p : Word C l b u) (h : l ≤ m) (g : b ≤ c) : Word C m c u :=
  ⟨p.size.widen h,fun i v => (p.atPos i v).widen g⟩

theorem congr (p : Word C l b u) (h : ∀ s, u s = a s) : Word C l b a := (funext h) ▸ p

theorem append (p : Word C l b u) (q : Word C m c a) (h : l < 50) :
    Word C (max l (m+1)) (max b (max c 52+1)) (fun s => u s ++ a s) := by
  constructor
  · exact (p.size.add q.size).congr fun _ => List.length_append.symm
  intro i v
  have e := (v.sub p.size).widen (show max 50 (l+1) ≤ 50 by omega)
  have w := (p.size.le v).widen (show max l (max 50 1+1) ≤ 51 by omega)
  exact ((p.atPos _ v).add ((q.atPos _ e).mul w)).congr fun s =>
    (append_cell (u s) (a s) (i s)).symm

end Word

end FccHP.Series
