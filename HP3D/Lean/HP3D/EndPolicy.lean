module

public import HP3D.TerminalLoad

/-! Give terminal requests and requests preceding an unreserved target access to the same proactive lifts and releases. Keep the original instructions elsewhere. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

def ending (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.inner k x ∧ s.active k ∧ s.lookup Profile.missed a r k x ∧
    ¬s.lookup firstD a r k x ∧ (s.lookup (after Profile.missed) a r k x = false ∨
      s.lookup Profile.reserved a r (target k) (later k x) = false)

def extension (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  ending s a r k x ∧ (canLift s a r (target k) x ∨ Release.relinquished h (target k) x)

def policy (h : r+s.len ≤ a.length) : Control := fun k x =>
  if extension h k x then Mode.cross else Release.order h k x

def row (h : r+s.len ≤ a.length) (k : ℕ) := (Release.changeAt h (policy h) k).reroute

variable (h : r+s.len ≤ a.length)

theorem selective : Selective s a r (policy h) := by
  intro k x e
  unfold policy at e
  split at e
  · simp at e
  exact Release.selective h k x e

theorem kept (v : available s a r (Release.order h) k x t) :
    available s a r (policy h) k x t := by
  rcases v with e|e|⟨g,d,m⟩
  · exact .inl e
  · exact .inr (.inl e)
  have n : ¬extension h k x := fun q => q.1.2.2.2.1 d
  exact .inr (.inr ⟨g,d,by rw [policy,ite_eq_right n]; exact m⟩)

theorem reach (m : policy h k x ≠ stay)
    (v : (u = 0 ∧ (policy h k x ≠ over ∨ t = top)) ∨
      (u = -1 ∧ (policy h k x = lifted ∨ (policy h k x = over ∧ t = Tier.base)))) :
    let y := if u = 0 then x else earlier k x
    s.active k ∧ s.band y ∧ Release.offered h (target k) y t := by
  by_cases g : extension h k x
  · have e : policy h k x = Mode.cross := ite_eq_left g
    simp [e] at v
    rw [v]
    refine ⟨g.1.2.1,g.1.1.1,?_⟩
    rcases g.2 with b|b
    · have y : instructions s a r (target k) x = lifted := ite_eq_left b
      exact .inl (.inr (.inr ⟨b.1.2.1,b.1.2.2.1,(Release.lifts h _ _).mpr y⟩))
    exact .inr b
  have e : policy h k x = Release.order h k x := ite_eq_right g
  rw [e] at m v
  exact Release.reach h m v

theorem visit (hk : k ≤ s.last) (e : (row h k).abroad i u t) :
    let x := (s.frame k).port i
    let y := if u = 0 then x else earlier k x
    s.active k ∧ s.band y ∧ Release.offered h (target k) y t := by
  rcases (Release.changeAt h (policy h) k).outgoing e with b|⟨m,rfl⟩
  · rw [Line.abroad,at_row h (policy h) hk] at b
    simp only [indexed,choose] at b
    split at b
    · exact reach h b.1 b.2
    simp at b
  change Release.owner h k i at m
  obtain ⟨_,_,_,g,d,z⟩ := m
  exact ⟨g,d,.inl (.inl z)⟩

def board : Board s a r where
  rows := row h
  exactData k hk := by
    change (line h (policy h) k).a = _
    rw [at_row h _ hk]; rfl
  side _ hk := (Release.changeAt h (policy h) _).clear (selective_side h (selective h) hk)
  host k hk i _ u t _ e := by
    obtain ⟨b,w,z⟩ := visit h hk e
    obtain ⟨l,f,y,_⟩ := s.target_ok b
    obtain ⟨j,d,p⟩ := s.frame_has l w
    refine ⟨b,j,?_,?_,?_⟩
    · change j < (line h (policy h) _).n
      rwa [sized h _ l]
    · rcases z with q|q
      · exact (Release.changeAt h (policy h) _).free_remains (is_free h l w d p (kept h q))
      exact Release.released h _ q p t
    simp only [pathAt,Prod.mk_add_mk,p,y,f,targetZ]
    have v := face k
    rcases Line.abroad_one e with rfl|rfl <;> rcases v with v|v <;>
      simp [earlier,v,side,axis] <;> omega


end Endcap
end
end HP3D.Lower.Patch
