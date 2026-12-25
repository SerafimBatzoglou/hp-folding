module

public import HP3D.EndPairs

/-! A single-partner pair may be changed to a vacancy job at any phase, provided the target remains bare. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

def aperture (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.inner k x ∧ s.active k ∧ s.active (target k) ∧ s.lookup oneNext a r k x ∧
    s.lookup Release.longStart a r (target k) x ∧ s.lookup Release.safePos a r (target (target k)) x

def hole (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  aperture s a r k x ∧ Release.paired h k x

def changes (h : r+s.len ≤ a.length) : Flags := fun k i =>
  k ≤ s.last ∧ i < s.size k ∧ hole h k ((s.frame k).port i)

variable (h : r+s.len ≤ a.length)

theorem admit (hk : k ≤ s.last) (e : Release.vacancy s a r k x) : hole h k x := by
  obtain ⟨j,d,p⟩ := s.frame_has hk e.1.1
  have y := (Release.jobs_at h hk d p e).1
  obtain ⟨g,u,v,f,w,z⟩ := e
  rw [lead,ite_eq_left rfl,lookup_both,Bool.and_eq_true] at f
  exact ⟨⟨g,u,v,f.2,w,z⟩,(Release.paired_at h d p).mpr (Line.pair_iff.mpr (.inr y))⟩

theorem excludes (e : aperture s a r k x) : ¬extension h k x := by
  obtain ⟨g,_,_,_,v,t⟩ := e
  rw [Release.longStart,lookup_both,Bool.and_eq_true] at v
  rintro ⟨_,l|l⟩
  · exact Bool.noConfusion ((Release.safe_info t).2.1.symm.trans l.2.2)
  exact (Release.zero h l g.1).2.1 v.1

theorem jobs_at (hk : k ≤ s.last) (l : i < s.size k)
    (p : (s.frame k).port i = x) (e : hole h k x) :
    (row h k).job i = .two .save ∧
      ∃ j : ℕ, (s.frame (target k)).port j = x ∧
        (row h (target k)).job j = .two .skip := by
  have z := job_pair h hk e.1.1 l p e.2 (excludes h e.1)
  obtain ⟨⟨g,v,_,d,b,f⟩,_⟩ := e
  rw [Release.longStart,lookup_both,Bool.and_eq_true] at b
  rw [ite_eq_left d] at z
  obtain ⟨m,_,c,_⟩ := s.target_ok v
  have t : s.inner (target k) x := by unfold inner later; rw [c]; exact g
  obtain ⟨j,q,w⟩ := s.frame_has m g.1
  have a' := Release.first_job h m t q w b.1 (Release.safe_stays h f)
  have n : ¬s.lookup oneNext a r (target k) x := by
    rw [s.lookup_eq h m g.1 q w,oneNext,decide_eq_true_eq]
    have e := b.2
    rw [s.lookup_eq h m g.1 q w] at e
    have z' := of_decide_eq_true e
    omega
  rw [ite_eq_right n] at a'
  have e := (Release.paired_at h q w).mpr (Line.pair_iff.mpr (.inl a'))
  have k' : ¬extension h (target k) x := fun y => y.1.2.2.2.1 b.1
  exact ⟨z,j,w,by rw [job_pair h m t q w e k',ite_eq_right n]⟩

theorem allowed : (board h).Vacancies (changes h) := by
  constructor
  · rintro k i ⟨l,d,p⟩
    exact (jobs_at h l d rfl p).1
  · rintro k i ⟨_,_,p⟩
    exact ⟨p.1.1.1,p.1.2.1⟩
  rintro k i ⟨l,d,p⟩
  exact (jobs_at h l d rfl p).2

def chart := (board h).updated (changes h)

theorem legal : Legal s a r (chart h) := (allowed h).legal h

theorem earns : ∃ B, credit (Profile.segment a r s.len) B ≤
    10*gain 6 (Profile.segment a r s.len) + 176280 ∧ Release.pays s (chart h) B :=
  (legal h).earns h

end Endcap
end
end HP3D.Lower.Patch
