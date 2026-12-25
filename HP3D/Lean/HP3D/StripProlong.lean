module

public import HP3D.StripBalance

/-! An ordinary chain may absorb one further flag into its last bridge without reducing the payment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Dense

variable {i j k M Z v : ℕ} {u : Flags}

theorem plain_append (w : Flags) (x : Bool) : plainCost w ≤ plainCost (w++[x]) := by
  simp only [plainCost,List.length_append,List.length_cons,List.length_nil,List.count_append]
  cases x <;> simp <;> split_ifs <;> omega

theorem Ordinary.longer {c : Call} (h : Ordinary M Z c j) (x : Bool)
    (e : c.word.length ≤ Z) : Stock M Z c.i j (c.word++[x]) c.amount := by
  let b : Call := { c with exit := c.exit++[x], leaves := by simp }
  have r := c.leaves
  have l := List.length_pos_iff.mpr r
  have a : Ordinary M Z b j := by
    refine ⟨h.left,h.right,h.bound,h.short,?_,⟨h.legal.1,b.leaves,?_⟩,
      h.cost.trans (Nat.add_le_add_left (plain_append c.exit x) _)⟩
    · simp only [b,List.length_append,List.length_cons,List.length_nil]
      simp only [Call.word,List.length_append] at e
      omega
    · intro _ t
      have := congrArg List.length t
      simp only [b,List.length_append,List.length_nil,List.length_cons] at this
      omega
  have t : c.word++[x] = b.word := List.append_assoc ..
  rw [t]
  exact .one a

theorem Stock.longer (h : Stock M Z i j u v) (x : Bool) (e : u.length ≤ Z) :
    Stock M Z i j (u++[x]) v := by
  induction h with
  | one a => exact a.longer x e
  | cons a _ ih =>
    rw [List.append_assoc]
    rw [List.length_append] at e
    exact .cons a (ih (by omega))

end Dense

end Detour.Library
end HP3D.Profile.Runs.Strip
