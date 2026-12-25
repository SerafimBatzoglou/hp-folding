module
public import TriAPX.FrontRoute

/-! Read all paired strips of the enlarged outer text. The third
sector carries the wall and the patch traces. -/
@[expose] public section
namespace TriAPX.Slots.GuardScale
open Finset Triples
variable {k : ℕ} {α : Type} [Fintype α] (S : GuardScale k) (C : S.core.Crown)
  {D : Triples (α × Bool)} (H : D.Traces C.path univ)

-- Shift the entire trace before specializing to the long guard path.
def prependTrace (X Y : Route) (d : ℕ) (H : D.Traces Y univ)
    (len : X.len = (d : ℤ)+Y.len)
    (shift : ∀ t : ℤ, 0 ≤ t → X.atTime ((d : ℤ)+t) = Y.atTime t) :
    (D.delay d).Traces X univ where
  length := by
    change ((d+D.s : ℕ) : ℤ) = X.len
    rw [Nat.cast_add,len,H.length]
  place := H.place
  unique := H.unique
  step := H.step
  rev := H.rev
  first a h t := by
    change 1 ≤ d+D.pos (a,t)
    have := H.first a h t
    omega
  last a h t := by
    change d+D.pos (a,t)+4*D.tag (a,t)+7 ≤ d+D.s
    have := H.last a h t
    omega
  trace a h t i l u := by
    have := H.first a h t
    change X.atTime (((d+D.pos (a,t) : ℕ) : ℤ)-1+i) = _
    rw [Nat.cast_add,add_sub_assoc,add_assoc,shift _ (by omega)]
    exact H.trace a h t i l u

def delayed : (D.delay S.span).Traces (S.path C) univ :=
  prependTrace (S.path C) C.path S.span H
    (congrArg (· + C.path.len) S.three_time.symm) (S.suffixAt C)

def assembleTrace {γ : Type} [Fintype γ] (L : Inlay α Bool γ)
    (X : Route) (Y : Bool → Route) (s : Bool → ℕ)
    (e : L.start = s) (outer : L.outer.Traces X univ)
    (inner : ∀ b, (L.localText b).Traces (Y b) univ)
    (read : ∀ b t, 0 ≤ t → t ≤ (Y b).len →
      X.atTime ((s b : ℤ)+t) = (Y b).atTime t) : L.Scene X ∅ where
  outer := outer
  part := Y
  inner := inner
  matchAt b _ := by rw [e]; exact read b

def scene : (S.assemble D).Scene (S.path C) ∅ :=
  assembleTrace (S.assemble D) (S.path C) S.part S.start rfl
    (S.delayed C H) S.traced (S.matchAt C)

variable [DecidableEq α]

def traces : (S.joint D).Traces (S.path C) univ := by
  have q := (S.scene C H).traces
  rw [show Inlay.kept (α := α) (γ := Fin (4*k)) (∅ : Finset Bool) = univ by
    simp [Inlay.kept]] at q
  exact q

end TriAPX.Slots.GuardScale
