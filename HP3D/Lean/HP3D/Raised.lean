module

public import HP3D.Transfer

/-! The two-step crossover over an occupied single. It only
requires the third ray strictly *above* its entrance. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def upperRay (a d : Cell) := Set.range (fun k => ray a d (k+1))

def crossing (a b c d : Cell) := lanes a b d ∪ upperRay c d

structure Raised (a b c d : Cell) : Prop where
  direction : Step 0 d
  adjacent : Step a b
  first : Step a (c+d)
  second : Step b (c+d)
  separate : ∀ i j, ray a d i ≠ ray b d j
  left : ∀ i j, ray a d i ≠ ray c d j
  right : ∀ i j, ray b d i ≠ ray c d j

namespace Raised
variable {a b c d x y : Cell} (h : Raised a b c d)
include h

theorem flip : Raised b a c d := by
  exact ⟨h.direction,h.adjacent.symm,h.second,h.first,fun i j => Ne.symm (h.separate j i),
    h.right,h.left⟩

theorem odd (m : ℕ) :
    Wire (crossing a b c d) a b (m+2+m) 4 := by
  have first : Step (ray a d m) (ray c d (m+1)) := by
    rw [ray_step]; unfold ray; rw [add_right_comm c]; exact h.first.shift _
  have second : Step (ray b d m) (ray c d (m+1)) := by
    rw [ray_step]; unfold ray; rw [add_right_comm c]; exact h.second.shift _
  have r := via first second.symm (h.separate m m)
  have e := ((rail a h.direction).forward m).append r (by
    rintro _ ⟨k,rfl⟩ t
    rcases t with t|t|t
    · exact t
    · exact (h.separate k m t).elim
    exact (h.left k (m+1) t).elim)
  have g := e.append ((rail b h.direction).backward m) (by
    rintro _ t ⟨k,rfl⟩
    rcases t with ⟨j,f⟩|t|t|t
    · exact (h.separate j k f).elim
    · exact (h.separate m k (Eq.symm t)).elim
    · exact t
    exact (h.right k (m+1) t).elim)
  rw [ray_zero,ray_zero] at g
  apply g.mono _ le_rfl
  rintro p ((l|t|t|t)|r)
  · exact .inl (.inl l)
  · exact .inl (.inl ⟨m,Eq.symm t⟩)
  · exact .inl (.inr ⟨m,Eq.symm t⟩)
  · exact .inr ⟨m,Eq.symm (Set.mem_singleton_iff.mp t)⟩
  exact .inl (.inr r)

theorem connect (n : ℕ) (hn : 0 < n) :
    Wire (crossing a b c d) a b n 4 := by
  let m := (n-1)/2
  by_cases r : n = m+1+m
  · have s : Step (ray a d m) (ray b d m) := h.adjacent.shift _
    have g := connect_rails (rail a h.direction) (rail b h.direction) h.separate _ _ s
    rw [ray_zero,ray_zero] at g
    rw [r]
    exact g.mono Set.subset_union_left (by decide)
  rw [show n = m+2+m by omega]
  exact h.odd _

theorem route (i : Step x a) (j : Step y b) (ne : x ≠ y)
    (hx : x ∉ crossing a b c d) (hy : y ∉ crossing a b c d)
    {m : ℕ} (hm : 2 ≤ m) : AtBoth m 6 x y (crossing a b c d) := by
  have e : crossing b a c d = crossing a b c d := by
    unfold crossing lanes; rw [Set.union_comm (Set.range (ray b d))]
  have f := enter_exit (h.connect (m-1) (by omega)) i j.symm ne hx hy
  have g := h.flip.connect (m-1) (by omega)
  rw [e] at g
  have k := enter_exit g j i.symm ne.symm hy hx
  have s : m-1+2 = span [m] := by simp [span,body]; omega
  rw [s] at f k
  exact ⟨endpoints _ f,endpoints _ k⟩

end Raised

variable {y : ℤ}
def highSlot (x y z : ℤ) := upperRay (tip x y z) (out y)

theorem highSlot_sub (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    highSlot x y z ⊆ slot x y z := by
  rintro _ ⟨i,rfl⟩; exact in_slot _ _ _ hy _

theorem highSlot_clear (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    tip x y z ∉ highSlot x y z := by
  rintro ⟨i,h⟩
  have p : Step 0 (out y) := by rcases hy with rfl|rfl <;> unfold Step Adj <;> decide
  have := (rail (tip x y z) p).inj (h.trans (ray_zero _ _).symm)
  omega

theorem bypass (x z : ℤ) (hy : y = 0 ∨ y = 1) {m : ℕ} (hm : 2 ≤ m) :
    AtBoth m 6 (pt (x+side y) y z) (pt x y z)
      (slot (x+side y) y (z-side y) ∪ slot x y z ∪ highSlot x y (z-side y)) := by
  let a := tip (x+side y) y (z-side y)
  let b := tip x y z
  let c := tip x y (z-side y)
  have e : Raised a b c (out y) := by
    refine ⟨?_,?_,?_,?_,ray_apart 0 ?_ rfl,ray_apart 0 ?_ rfl,ray_apart 2 ?_ rfl⟩
    · rcases hy with rfl|rfl <;> unfold Step Adj <;> decide
    · rcases hy with rfl|rfl <;> simp [a,b,tip,step_delta,side] <;> decide
    · rcases hy with rfl|rfl <;> simp [a,c,tip,step_delta,side,out] <;> decide
    · rcases hy with rfl|rfl <;> simp [b,c,tip,step_delta,side,out] <;> decide
    all_goals simp only [a,b,c,tip,px,pz,side]; omega
  have sub : crossing a b c (out y) ⊆
      slot (x+side y) y (z-side y) ∪ slot x y z ∪ highSlot x y (z-side y) := by
    rintro _ ((⟨k,rfl⟩|⟨k,rfl⟩)|t)
    · exact .inl (.inl (in_slot _ _ _ hy _))
    · exact .inl (.inr (in_slot _ _ _ hy _))
    exact .inr t
  have o : outside (crossing a b c (out y)) := by
    intro p h
    rcases sub h with (u|u)|u
    · exact slot_outside _ _ _ p u
    · exact slot_outside _ _ _ p u
    exact slot_outside _ _ _ p (highSlot_sub _ _ hy u)
  have j : Step (pt x y z) b := by
    rcases hy with rfl|rfl <;> simp [b,tip,step_delta] <;> decide
  have ne : pt (x+side y) y z ≠ pt x y z := by
    intro h
    have u := congrFun h 0
    simp only [px,side] at u; omega
  exact (e.route (shifted_entry _ _ hy) j ne (o.avoid hy _ _) (o.avoid hy _ _) hm).mono sub le_rfl

end HP3D.Lower
