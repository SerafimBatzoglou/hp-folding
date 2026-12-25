module

public import HP3D.JointPrice

/-! A deterministic role and extra-token issuer at each colored address. Neither depends on which interval needed the change. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

inductive Mark
  | demand
  | single
  | other
  deriving DecidableEq

abbrev Ink := ℤ → Pos → Mark

def decideRole (b : Job) (m : Pos → Mark) (x : Pos) : Role :=
  match b with
  | .one .lift => .start
  | .one .away => if m (x+(1,0)) = .demand then .pass else
      if m x = .demand ∧ m (x+(-1,0)) = .demand then .finish else .keep
  | .two .save => if m (x+(0,1)) = .demand then .draw else .slideSingle
  | .two .skip => .slideLong
  | .off => if m x = .demand then .resumeLong else .resumeSingle
  | _ => .keep

def issuer (m : Pos → Mark) (t : Token) : Pos :=
  if t.2 = center then t.1 else
    match m t.1 with
    | .demand => t.1
    | .single => t.1 - (0,1)
    | .other => t.1 - (1,1)

def Available (s : Slide) (b : Chart) (k : ℕ) (q : Token) :=
  Allowed s k q ∧ ∀ l ≤ s.last, color k = color l → ∀ j ≤ s.size l,
    ¬(b l j).has (pathAt s l j) q

structure Permit (s : Slide) (b : Chart) (m : Ink) (k i : ℕ) (w : Role) : Prop where
  row : k ≤ s.last
  step : i < s.size k
  live : w ≠ .keep
  prior : b k i = w.prior
  order : decideRole (b k i) (m (color k)) (pathAt s k i) = w
  band : w.first → s.band ((s.frame k).port i)
  stock : ∀ t ∈ w.extension, Available s b k (offset (pathAt s k i) t) ∧
    issuer (m (color k)) (offset (pathAt s k i) t) = pathAt s k i

variable {s : Slide} {b : Chart} {m : Ink} {k i : ℕ} {w u : Role} {r : Schedule}

theorem Permit.unique (a : Permit s b m k i w) (d : Permit s b m k i u) :
    w = u := a.order.symm.trans d.order

def Permitted (s : Slide) (b : Chart) (m : Ink) (r : Schedule) :=
  ∀ k i, r k i ≠ .keep → Permit s b m k i (r k i)

theorem Permitted.extra (v : Permitted s b m r) {t : Token} (d : reserve r s k i t) :
    Available s b k t ∧ issuer (m (color k)) t = pathAt s k i := by
  obtain ⟨u,h,rfl⟩ := d
  exact (v k i (fun e => by simp [e,Role.extension] at h)).stock u h

theorem Permitted.space (v : Permitted s b m r) : Space s r b := by
  refine ⟨fun _ _ _ _ _ h => (v.extra h).1.1,
    fun _ _ l g y _ _ j d _ h => (v.extra h).1.2 l g y j d,?_⟩
  intro k _ l _ c i _ j _ t a d
  have x := (v.extra a).2
  rw [c] at x
  exact Swap.inject c (x.symm.trans (v.extra d).2)

end Relay
end
end HP3D.Lower.Patch
