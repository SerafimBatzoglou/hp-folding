module

public import HP3D.StripBurstChart

/-! Numerical suffix checks retaining leading zeros in histories of different lengths. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def bitOf (x : Bool) : ℕ := if x then 1 else 0
def word : ℕ → ℕ → Flags
  | 0, _ => []
  | n+1, v => word n (v/2) ++ [decide (v%2=1)]

theorem code_append (a b : Flags) : code (a++b) = code a * 2^b.length + code b := by
  induction a with
  | nil => simp [code]
  | cons x a ih =>
    simp only [List.cons_append,code,List.length_append,pow_add,ih]
    split <;> ring

theorem code_tail (a : Flags) (x : Bool) : code (a++[x]) = code a * 2 + bitOf x := by
  rw [code_append]
  cases x <;> simp [code,bitOf]

theorem size_word (m v : ℕ) : (word m v).length=m := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp [word,ih]

theorem read_word (m v : ℕ) : code (word m v) = v%2^m := by
  induction m generalizing v with
  | zero => simp [code,word,Nat.mod_one]
  | succ m ih =>
    rw [word,code_tail,ih,pow_succ',Nat.mod_mul]
    simp only [bitOf,decide_eq_true_eq]
    split <;> omega

theorem code_inj {a b : Flags} (l : a.length=b.length) (e : code a=code b) : a=b := by
  induction a generalizing b with
  | nil => simpa using l.symm
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have f := code_lt a
      have g := code_lt b
      rw [l] at f
      simp only [code,l] at e
      have z : x=y := by cases x <;> cases y <;> simp_all;omega
      subst y
      rw [ih l (Nat.add_left_cancel e)]

theorem suffix_code {a : Flags} {n : ℕ} (l : n ≤ a.length) :
    ∃ b u, a=b++u ∧ u.length=n ∧ code u=code a%2^n := by
  refine ⟨a.take (a.length-n),a.drop (a.length-n),(List.take_append_drop ..).symm,?_⟩
  have e : (a.drop (a.length-n)).length=n := by rw [List.length_drop];omega
  refine ⟨e,?_⟩
  have r := code_append (a.take (a.length-n)) (a.drop (a.length-n))
  rw [List.take_append_drop,e] at r
  have u := code_lt (a.drop (a.length-n))
  rw [e] at u
  rw [r,mul_comm _ (2^n),Nat.mul_add_mod,Nat.mod_eq_of_lt u]

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
