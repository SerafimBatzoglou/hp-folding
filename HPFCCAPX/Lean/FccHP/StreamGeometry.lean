module

public import FccHP.ReferenceSites

/-! Reference locality throughout every stream and its subblocks.
This is a hypothesis of the local code proof verified for every fold. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}
variable {B : Finset (Inner g p)} {W : Finset (Endpoint g p)}
  {D : Family bits p g} {pos : 0 < bits} {w : Word} {f : Fold w} {h : D.Layout pos w}
  {code : V → Fin p → Bits bits}

open Alphabet

theorem stream_step (h : D.Layout pos w) (f : Fold w) (u : Stream g)
    (i j : Fin p) (next : i.val+1 = j.val) :
    atSite h f (endpoint u j) ∈ box (radius bits) (atSite h f (endpoint u i)) := by
  rcases u with ⟨a|a,b⟩
  · exact h.middle.step f a i j next
  · exact h.sides.step f a i j next

theorem stream_range (h : D.Layout pos w) (f : Fold w) (u : Stream g)
    (i j : Fin p) (n : ℕ) (eq : i.val+n = j.val) :
    atSite h f (endpoint u j) ∈ box (radius bits*n) (atSite h f (endpoint u i)) := by
  induction n generalizing j with
  | zero =>
    rw [show j = i by exact Fin.ext (by omega)]
    exact box_refl _ _
  | succ n ih =>
    let k : Fin p := ⟨i.val+n,by omega⟩
    rw [Nat.mul_succ]
    exact box_add (ih k rfl) (stream_step h f u k j (by dsimp [k]; omega))

theorem block (h : D.Layout pos w) (f : Fold w) (u : Stream g) (i j : Fin p) (n : ℕ)
    (low : i.val ≤ j.val) (high : j.val ≤ i.val+n) :
    atSite h f (endpoint u j) ∈ box (radius bits*n) (atSite h f (endpoint u i)) :=
  box_mono (stream_range h f u i j (j.val-i.val) (by omega))
    (Nat.mul_le_mul_left _ (by omega))

theorem parents (h : D.Layout pos w) (f : Fold w) (u v : Stream g) (a b i j : Fin p)
    (n S U : ℕ) (lo : a.val ≤ i.val) (hi : i.val ≤ a.val+n)
    (lo' : b.val ≤ j.val) (hi' : j.val ≤ b.val+n)
    (near : atSite h f (endpoint v j) ∈ box (4*S) (atSite h f (endpoint u i)))
    (scale : 4*S+2*radius bits*n ≤ U) :
    atSite h f (endpoint v b) ∈ box U (atSite h f (endpoint u a)) := by
  have first := block h f u a i n lo hi
  have last := box_symm (block h f v b j n lo' hi')
  apply box_mono (box_add (box_add first near) last)
  rw [Nat.mul_assoc] at scale
  omega

end Tripartite
end FccHP
