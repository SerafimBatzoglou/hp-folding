module
public import TriAPX.MountedBudget

/-! All slot-to-slot visits indexed in backbone order. At the slot line
the only identifications with short joins are consecutive ends. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i j : ℕ} {T : ℤ}

structure Rack (k : ℕ) (T : ℤ) where
  pos : 0 < T
  mount : ∀ r, r < 4*k → Mount k T r

namespace Rack
variable (A : Rack k T)

def unit (i : ℕ) (h : i < 8*k) := A.mount (strip k i) (in_range h)
def visit (i : ℕ) (h : i < 8*k) := (A.unit i h).draw (rear k i)
def join (i : ℕ) (h : Short k i) := h.draw (show 0 < 10*T by have := A.pos; omega)

theorem ends (h : i < 8*k) :
    (A.visit i h).start = (axis (10*T) (arm k i false),0) ∧
    (A.visit i h).finish = (axis (10*T) (arm k i true),0) :=
  (A.unit i h).endpoints _

theorem different_visits (h : i < 8*k) (g : j < 8*k) {z : Site}
    (x : (A.visit i h).visits z) (y : (A.visit j g).visits z) : i = j := by
  rcases lt_trichotomy (strip k i) (strip k j) with e|e|e
  · exact ((A.unit i h).separate (A.unit j g) e x y).elim
  · have aux (r s : ℕ) (l : r < 4*k) (u : s < 4*k) (b c : Bool) (eq : r = s)
        (p : ((A.mount r l).draw b).visits z) (q : ((A.mount s u).draw c).visits z) : b = c := by
      subst s
      cases b <;> cases c
      · rfl
      · exact ((A.mount r l).disjoint p q).elim
      · exact ((A.mount r l).disjoint q p).elim
      rfl
    have t := aux _ _ (in_range h) (in_range g) (rear k i) (rear k j) e x y
    have m := lookup h
    rw [e,t,lookup g] at m
    exact m.symm
  exact ((A.unit j g).separate (A.unit i h) e y x).elim

theorem different_joins (h : Short k i) (g : Short k j) {z : Site}
    (x : (A.join i h).visits z) (y : (A.join j g).visits z) : i = j := by
  by_contra ne
  exact h.separate g ne ((h.sites _ _).mp x) ((g.sites _ _).mp y)

theorem intersection (h : Short k i) (a : j < 8*k) {z : Site}
    (x : (A.join i h).visits z) (y : (A.visit j a).visits z) :
    (j+1 = i ∧ z = (A.join i h).start) ∨ (j = i ∧ z = (A.join i h).finish) := by
  have q : 0 < 10*T := by have := A.pos; omega
  have u := (h.sites q z).mp x
  obtain ⟨_,_,_,t,v⟩ := under_sites u
  have l := ((A.unit j a).footprint y).2.2.1
  have b := le_antisymm t l
  obtain ⟨o,p⟩ := (A.unit j a).bottom _ y b
  change z = (axis (10*T) (arm k j o),0) at p
  have eq : z.1 = axis (10*T) (start k i) ∨ z.1 = axis (10*T) (finish k i) := by
    have d := h.deep
    rcases v with v|v|v
    · change z.1 = axis (10*T) (min _ _) at v
      rcases min_choice (start k i) (finish k i) with e|e <;> rw [e] at v
      · exact Or.inl v
      exact Or.inr v
    · change z.1 = axis (10*T) (max _ _) at v
      rcases max_choice (start k i) (finish k i) with e|e <;> rw [e] at v
      · exact Or.inl v
      exact Or.inr v
    omega
  have inj : Function.Injective (axis (10*T)) := (show StrictMono _ from fun _ _ e => mono q e).injective
  have r := h.direction q
  have f := h.lt
  have d := h.pos
  rcases eq with g|g
  · left
    have e := inj ((congrArg Prod.fst p.symm).trans g)
    have m := (arm_inj a (show i-1 < 8*k by omega) e).1
    exact ⟨by omega,(Prod.ext g b).trans r.1.symm⟩
  have e := inj ((congrArg Prod.fst p.symm).trans g)
  exact Or.inr ⟨(arm_inj a f e).1,(Prod.ext g b).trans r.2.symm⟩

end Rack
end TriAPX.Slots
