module

public import HP3D.StripCatalog

/-! Dense rows only need direct HH steps. Check the ordered sites, including adjacency, disjointness and the free bridge slots, without adding the edges to the dictionary of detours. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Solid

def direct (x y : ℕ) : Arc := ⟨x,y,true,0,0,0,0⟩

def arcsOf : List ℕ → ℕ → List Arc
  | [], _ => []
  | x::l, y => direct x (l.headD y) :: arcsOf l y

def terms : ℕ → ℕ
  | 0 => 0
  | n+1 => 4096*terms n+1

structure Item where
  panel : Panel
  sources : List ℕ

def Item.walk (a : Item) := arcsOf a.sources a.panel.finish

def Item.batch (a : Item) : Batch :=
  ⟨a.panel,a.sources.length,[],[⟨terms a.sources.length,[]⟩]⟩

def Item.ok (a : Item) :=
  a.panel.ok && a.panel.check (draw a.walk a.panel.finish) &&
    a.walk.all (fun c => c.test 0)

theorem length (l : List ℕ) (y : ℕ) : (arcsOf l y).length=l.length := by
  induction l <;> simp [arcsOf, *]

theorem use_direct {l : List ℕ} {d u : ℕ} {w : Gaps} {D : Finset Site}
    (r : Request l.length d w u) (e : d=terms l.length) (y : ℕ) :
    Uses D (arcsOf l y) w u := by
  induction l generalizing d w u with
  | nil => cases r; exact .nil
  | cons x l ih =>
    cases r with
    | cons h g =>
      rw [List.length_cons,terms] at e
      subst d
      apply Uses.cons
      · apply Claim.use (T:=0) (by simp [Covers]) _ h
        rw [show (4096*terms l.length+1)%4096=1 by omega]
        simp [honors,direct,Nat.testBit]
      exact ih g (by omega)

theorem Item.grants {a : Item} (h : a.ok=true) {r : Row} (e : r ∈ a.batch.rows) :
    Grants a.batch.panel a.batch.count r.terms := by
  simp only [batch,List.mem_singleton] at e
  subst r
  intro w u k z
  simp only [ok,Bool.and_eq_true,List.all_eq_true] at h
  have g : Uses a.panel.bank a.walk w u := use_direct k rfl _
  have t := Panel.checked h.1.1 h.1.2 (fun _ i => Arc.sound (h.2 _ i)) g
  have j := h.1.1
  simp only [Panel.ok,Bool.and_eq_true,decide_eq_true_eq] at j
  have v := t.raiseTo z (slots j.1.1.1 t.pos _)
  rw [walk,length] at v
  exact v

end Detour.Solid

end HP3D.Profile.Runs.Strip
