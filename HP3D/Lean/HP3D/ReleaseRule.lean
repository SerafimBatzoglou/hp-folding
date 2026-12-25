module

public import HP3D.ReleaseSlot

/-! One physical bridge implementing bypass, lift and release
simultaneously. Spare reassignments are also available to later
rules if a matched owner ceases to be a repair partner. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Release

variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

def row (h : r+s.len ≤ a.length) (k : ℕ) := (changeAt h (order h) k).reroute

def offered (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) (t : Tier) :=
  available s a r (order h) k x t ∨ relinquished h k x

theorem reach (h : r+s.len ≤ a.length) (m : order h k x ≠ stay)
    (v : (u = 0 ∧ (order h k x ≠ over ∨ t = top)) ∨
      (u = -1 ∧ (order h k x = lifted ∨ (order h k x = over ∧ t = Tier.base)))) :
    let y := if u = 0 then x else earlier k x
    s.active k ∧ s.band y ∧ offered h (target k) y t := by
  by_cases g : grant h k x
  · have e : order h k x = Mode.cross := ite_eq_left g
    simp [e] at v
    rw [v]; exact ⟨g.1,g.2.1,.inr g.2.2.2⟩
  have e : order h k x = instructions s a r k x := ite_eq_right g
  rw [e] at m v
  obtain ⟨b,d⟩ := (authorized s a r).access m v
  exact ⟨(authorized s a r).active k x m,b,.inl (by simpa only [available,lifts] using d)⟩

theorem visit (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (e : (row h k).abroad i u t) :
    let x := (s.frame k).port i
    let y := if u = 0 then x else earlier k x
    s.active k ∧ s.band y ∧ offered h (target k) y t := by
  rcases (changeAt h (order h) k).outgoing e with b|⟨m,rfl⟩
  · rw [Line.abroad,at_row h (order h) hk] at b
    simp only [indexed,choose] at b
    split at b
    · exact reach h b.1 b.2
    simp at b
  change owner h k i at m
  obtain ⟨_,_,_,g,d,z⟩ := m
  exact ⟨g,d,.inl (.inl z)⟩

def board (h : r+s.len ≤ a.length) : Board s a r where
  rows := row h
  exactData k hk := by
    change (line h (order h) k).a = _
    rw [at_row h _ hk]; rfl
  side _ hk := (changeAt h (order h) _).clear (selective_side h (selective h) hk)
  host k hk i _ u t _ e := by
    obtain ⟨b,w,z⟩ := visit h hk e
    obtain ⟨l,f,y,_⟩ := s.target_ok b
    obtain ⟨j,d,p⟩ := s.frame_has l w
    refine ⟨b,j,?_,?_,?_⟩
    · change j < (line h (order h) _).n
      rwa [sized h _ l]
    · rcases z with q|q
      · exact (changeAt h (order h) _).free_remains (is_free h l w d p q)
      exact released h _ q p t
    simp only [pathAt,Prod.mk_add_mk,p,y,f,targetZ]
    have v := face k
    rcases Line.abroad_one e with rfl|rfl <;> rcases v with v|v <;>
      simp [earlier,v,side,axis] <;> omega

theorem earnings (h : r+s.len ≤ a.length) :
    ∃ B, credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
      ∀ k ≤ s.last, ∀ i ≤ s.size k,
        Job.report (color k) (pathAt s k i) ((row h k).job i) ⊆ B :=
  ((board h).legal h).earns h

end Release
end
end HP3D.Lower.Patch
