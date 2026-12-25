module

public import HP3D.StripPins

/-! A finite row test yields a paid section at every height for any assignment of gaps supported by its arcs. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
noncomputable section

structure Panel where
  x : ℕ
  y : ℕ
  n : ℕ
  E : ℕ

namespace Panel

def ok (p : Panel) : Bool :=
  decide (facing p.x p.y) && decide (0 < p.n) && decide (p.E < bit (429*p.n)) &&
    (p.E &&& rails p.n == 0)

def start (p : Panel) := pin p.x 0
def finish (p : Panel) := pin p.y (p.n-1)
def held (p : Panel) := rails p.n ||| p.E

def check (p : Panel) (f : Foot) : Bool :=
  f.clear && (f.start == p.start) && (f.held == p.held) && fits f.used p.x p.y p.n

def more (p : Panel) (z : ℤ) := (rise z).carry (marks p.E)
def bank (p : Panel) := donors 0 p.n (marks p.E)
def price (p : Panel) := mass 0 p.n (marks p.E)

variable {p : Panel} {l : List Arc} {w : Gaps} {u : ℕ}

theorem checked (a : p.ok = true) (b : p.check (draw l p.finish) = true)
    (h : ∀ c ∈ l, c.Sound) (g : Uses p.bank l w u) :
    Section w p.x p.y 0 p.n (marks p.E) (125*l.length) (p.price+2*u) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  simp only [check,Bool.and_eq_true,beq_iff_eq] at b
  obtain ⟨⟨⟨d,e⟩,v⟩,t⟩ := a
  obtain ⟨⟨⟨q,s⟩,r⟩,f⟩ := b
  have eq : marks (draw l p.finish).held = retained 0 p.n (marks p.E) := by
    rw [r,held,join_marks,rails_marks,retained]
  have j := assemble g h q (by rw [eq]; exact includes ..)
  have X : p.x ≤ 16 := by unfold facing at d; omega
  have Y : p.y ≤ 16 := by unfold facing at d; omega
  have a : point p.start = pt p.x 0 0 := by simp [start,pin_point X]
  have z : point p.finish = pt p.y 0 (0+p.n-1) := by
    rw [finish,pin_point Y,show ((p.n-1:ℕ):ℤ)=0+p.n-1 by omega]
  rw [s,a,z,eq] at j
  exact ⟨e,slots d e _,extra_marks v t,u,le_rfl,
    j.mono (fits_bay f e) le_rfl (Subset.refl _) (Subset.refl _) le_rfl⟩

theorem place (a : p.ok = true) (b : p.check (draw l p.finish) = true)
    (h : l ⊆ arcs) (g : Uses p.bank l w u) (z : ℤ) :
    Section w p.x p.y z p.n (p.more z) (125*l.length) (p.price+2*u) := by
  have f := checked a b (fun _ e => arc_sound (h e)) g
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at a
  exact f.raiseTo z (slots a.1.1.1 f.pos _)

end Panel
end
end Detour

end HP3D.Profile.Runs.Strip
