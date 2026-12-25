module

public import HP3D.HardTarget

/-! The three-row vacancy event restores the H at the source while
keeping both endpoint H's. All such events can be applied at once. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
namespace Release

def vacancy (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.inner k x ∧ s.active k ∧ s.active (target k) ∧
    s.lookup (lead true) a r k x ∧ s.lookup longStart a r (target k) x ∧
    s.lookup safePos a r (target (target k)) x

def changes (s : Slide) (a : Gaps) (r : ℕ) : Flags := fun k i =>
  k ≤ s.last ∧ i < s.size k ∧ vacancy s a r k ((s.frame k).port i)

variable {s : Slide} {a : Gaps} {r k i : ℕ} {x : ℤ}

theorem jobs_at (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (l : i < s.size k)
    (p : (s.frame k).port i = x) (e : vacancy s a r k x) :
    (row h k).job i = .two .save ∧
      ∃ j : ℕ, (s.frame (target k)).port j = x ∧
        (row h (target k)).job j = .two .skip := by
  obtain ⟨g,v,_,d,b,f⟩ := e
  rw [lead,ite_eq_left rfl,lookup_both,Bool.and_eq_true] at d
  rw [longStart,lookup_both,Bool.and_eq_true] at b
  have y := first_stays h b.1 (safe_info f).2.1
  have u := first_job h hk g l p d.1 y
  rw [ite_eq_left d.2] at u
  obtain ⟨m,_,c,_⟩ := s.target_ok v
  have t : s.inner (target k) x := by unfold inner later; rw [c]; exact g
  obtain ⟨j,q,w⟩ := s.frame_has m g.1
  have z := first_job h m t q w b.1 (safe_stays h f)
  refine ⟨u,j,w,?_⟩
  have n : ¬s.lookup oneNext a r (target k) x := by
    rw [s.lookup_eq h m g.1 q w,oneNext,decide_eq_true_eq]
    have e := b.2
    rw [s.lookup_eq h m g.1 q w] at e
    have z' := of_decide_eq_true e
    omega
  rwa [ite_eq_right n] at z

theorem allowed (h : r+s.len ≤ a.length) : (board h).Vacancies (changes s a r) := by
  constructor
  · rintro k i ⟨l,d,p⟩
    exact (jobs_at h l d rfl p).1
  · rintro k i ⟨_,_,p⟩
    exact ⟨p.1.1,p.2.1⟩
  rintro k i ⟨l,d,p⟩
  exact (jobs_at h l d rfl p).2

def finalChart (h : r+s.len ≤ a.length) := (board h).updated (changes s a r)

theorem complete (h : r+s.len ≤ a.length) : Legal s a r (finalChart h) :=
  (allowed h).legal h

def pays (s : Slide) (b : Chart) (B : Finset Site) := ∀ k ≤ s.last, ∀ i ≤ s.size k,
  Job.report (color k) (pathAt s k i) (b k i) ⊆ B

theorem earnings_after (h : r+s.len ≤ a.length) :
    ∃ B, credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
      pays s (finalChart h) B := (complete h).earns h

theorem restored_at {B : Finset Site} (h : r+s.len ≤ a.length) (q : pays s (finalChart h) B)
    (hk : k ≤ s.last) (v : vacancy s a r k x) : station k x ∈ B := by
  obtain ⟨j,d,p⟩ := s.frame_has hk v.1.1
  have g : changes s a r k j := ⟨hk,d,by rwa [p]⟩
  apply q k hk j d.le
  simp [finalChart,Board.updated,alter,g,Job.report,Duo.more,pathAt,point,p,station]

end Release
end
end HP3D.Lower.Patch
