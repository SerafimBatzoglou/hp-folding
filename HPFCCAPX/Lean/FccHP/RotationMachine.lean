module

public import FccHP.RotationBudget

/-! A single-tape polynomial-time producer of the ceiling-level tower table for any raw query. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def initial (H : Seed q) (a : Data) := Orbit.clock (target a) (stage H (target a) 0)

def fixed (H : Seed q) :=
  unaries ((q^8)^0) ++ rows (entries (Expander.tower H 0))

theorem boot (H : Seed q) (a : Data) :
    initial H a = unaries (2*target a+1) ++
      (unaries 0 ++ (unaries (target a) ++ fixed H)) := by
  rw [initial,Port.clock,stage,Nat.zero_min]
  rfl

theorem first (H : Seed q) : Fast (initial H) := by
  have v := root (const home 0)
  have a := Series.unary (Port.codeCost v) (by decide)
  have b := Series.unary (const home 0) (by decide)
  have z := (Series.unary v (by decide)).append (GraphRow.fixed home (fixed H)) (by decide)
  have r := a.append (b.append z (by decide)) (by decide)
  obtain ⟨m⟩ := Series.compile (F := fun x => initial H x.2)
    (r.congr (fun s => (boot H s.1.2).symm)) (by decide) (by decide)
  exact ⟨m.unary⟩

theorem producer (h : 1 < q^8) (H : Seed q) : Fast (generate H) := by
  have z : 0 < q := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at h
  obtain ⟨a⟩ := first H
  obtain ⟨b⟩ := stepCost z H
  obtain ⟨w⟩ := (process h H).iterate b (fun N i _ => nextStage h H N i)
  let r : TM0ComputableInPolyTime (initial H) id (generate H) :=
    Keep.retype w target (fun _ => rfl) (output h H)
  let p : TM0ComputableInPolyTime id (initial H) id :=
    Keep.retype a id (fun _ => rfl) (fun _ => rfl)
  exact ⟨p.comp r⟩

end FccHP.Rotation
