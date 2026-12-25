module

public import FccHP.RouteChannels

/-! Attach disjoint short paths from the actual strand ends to
the ranked planes, and account for their lengths. -/
@[expose] public section
namespace FccHP.Route
variable {k : ℕ} {i j : Fin k} {t : Fin k → Tip}
variable {B : ℤ} {p q : Fin k → Tip} {x : Site}

def Inside (B : ℤ) (x : Site) := -30*B ≤ x.1 ∧ x.1 ≤ 30*B ∧ x.2.1 ≤ 40*B

structure Lead (B : ℤ) (s : Bool) (p : Tip) where
  tip : Site
  region : Site → Prop
  len : ℤ
  short : len ≤ 100*B
  inside : ∀ x, region x → Inside B x
  path : Connect tip (p.atPlane s (30*B)) len region

theorem Lead.exit {s : Bool} {u : Tip} (a : Lead B s u) :
    a.region (u.atPlane s (30*B)) := by
  obtain ⟨f,h⟩ := a.path
  exact h.finish ▸ h.inside _ h.nonneg le_rfl

variable (a : ∀ i, Lead B true (p i)) (b : ∀ i, Lead B false (q i))

def sides (i : Fin k) (x : Site) := (a i).region x ∨ (b i).region x

structure Leads (B : ℤ) (p q : Fin k → Tip) (a : ∀ i, Lead B true (p i))
    (b : ∀ i, Lead B false (q i)) : Prop extends Ready B p q where
  across : ∀ i x, (a i).region x → (b i).region x → False
  apart : ∀ i j, i ≠ j → ∀ x, sides a b i x → sides a b j x → False

def corridor (i : Fin k) (x : Site) := ((a i).region x ∨ channel B p q i x) ∨ (b i).region x

theorem side_inside (m : sides a b i x) : Inside B x :=
  m.elim ((a i).inside x) ((b i).inside x)

theorem local_side (m : corridor a b i x) (loc : Inside B x) : sides a b i x := by
  rcases m with (u|c)|v
  · exact .inl u
  · rcases Ready.exterior c loc.1 loc.2.1 loc.2.2 with rfl|rfl
    · exact .inl (a i).exit
    · exact .inr (b i).exit
  · exact .inr v

namespace Leads
variable {a b} (d : Leads B p q a b)
include d

theorem disjoint (ne : i ≠ j) (m : corridor a b i x) (n : corridor a b j x) : False := by
  by_cases loc : Inside B x
  · exact d.apart i j ne x (local_side _ _ m loc) (local_side _ _ n loc)
  have only (u : Fin k) (e : corridor a b u x) : channel B p q u x := by
    rcases e with (e|e)|e
    · exact (loc ((a u).inside x e)).elim
    · exact e
    · exact (loc ((b u).inside x e)).elim
  exact d.toReady.separate ne (only _ m) (only _ n)

theorem connect (i : Fin k) :
    Connect (a i).tip (b i).tip (100000*B) (corridor a b i) := by
  let l := 100000*B - (a i).len - (b i).len
  have long : 1000*B ≤ l := by
    have := (a i).short
    have := (b i).short
    have := d.large
    unfold l
    omega
  have mid := d.toReady.connect i long
  have am := (a i).path.join mid (by
    intro x ax mx
    obtain ⟨lo,hi,low⟩ := (a i).inside _ ax
    exact (Ready.exterior mx lo hi low).resolve_right
      (fun eq => d.across i x ax (eq.symm ▸ (b i).exit)))
  have amb := am.join (b i).path.flip (by
    rintro x (ax|mx) bx
    · exact (d.across i x ax bx).elim
    obtain ⟨lo,hi,low⟩ := (b i).inside _ bx
    exact (Ready.exterior mx lo hi low).resolve_left
      (fun eq => d.across i x (eq.symm ▸ (a i).exit) bx))
  rw [show 100000*B = (a i).len+l+(b i).len by unfold l; omega]
  exact amb

end Leads
end FccHP.Route
