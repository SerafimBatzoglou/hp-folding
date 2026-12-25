module

public import HP3D.Vacancy

/-! The post-pairing vacancy replacement has the same deleted
stations as canceling the source first and pairing afresh. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
namespace Release
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x : ℤ}

def paired (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  ∃ i < s.size k, (s.frame k).port i = x ∧ (row h k).used (i+1)

def lost (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  paired h k x ∧ ¬vacancy s a r k x

def residual (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  s.lookup Profile.missed a r k x && decide (order h k x = stay) && !decide (vacancy s a r k x)

variable (h : r+s.len ≤ a.length)

theorem paired_at (l : i < s.size k) (p : (s.frame k).port i = x) :
    paired h k x ↔ (row h k).used (i+1) = true := by
  refine ⟨?_,fun v => ⟨i,l,p,v⟩⟩
  rintro ⟨j,_,q,v⟩
  have := same_port (q.trans p.symm)
  rwa [show i=j by omega]

theorem paired_before (l : i < s.size k) (p : (s.frame k).port i = x) :
    paired h k (earlier k x) ↔ (row h k).used i = true := by
  cases i with
  | zero =>
    rw [Line.used]
    refine iff_of_false ?_ (by decide)
    rintro ⟨j,_,v,_⟩
    have w : (s.frame k).port (j+1:ℕ) = x := by
      rw [s.next_port,v,earlier,add_sub_cancel_right]
    have := same_port (w.trans p.symm)
    omega
  | succ i =>
    apply paired_at h (by omega : i < s.size k)
    rw [earlier,← p,s.next_port,sub_add_cancel]

theorem paired_rule (hk : k ≤ s.last) (g : s.inner k x) :
    paired h k x ↔ (s.lookup Profile.missed a r k x ∧ order h k x = stay) ∧
      ¬paired h k (earlier k x) := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  rw [paired_at h l p,paired_before h l p,Line.used,denied_at h hk g l p]
  simp

include h in
theorem after_vacancy (hk : k ≤ s.last) (v : vacancy s a r k (earlier k x)) :
    s.lookup Profile.missed a r k x = false := by
  have t := v.2.2.2.1
  rw [lead,ite_eq_left rfl,lookup_both,Bool.and_eq_true] at t
  have q := after_eq h hk v.1 Profile.missed
  rw [show later k (earlier k x) = x by simp [later,earlier]] at q
  rw [q]
  obtain ⟨i,l,p⟩ := s.frame_has hk v.1.1
  have y := t.2
  rw [s.lookup_eq h hk v.1.1 l p,oneNext,decide_eq_true_eq] at y
  rw [s.lookup_eq h hk v.1.1 l p]
  simp [after,Profile.missed,Scan.miss,y]

theorem recurrence (hk : k ≤ s.last) (g : s.inner k x) :
    lost h k x ↔ residual h k x ∧ ¬lost h k (earlier k x) := by
  simp only [lost,residual,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,paired_rule h hk g]
  have := after_vacancy (x:=x) h hk
  grind

theorem retained {B : Finset Site} (b : pays s (finalChart h) B)
    (hk : k ≤ s.last) (g : s.band x) (e : ¬lost h k x) : station k x ∈ B := by
  by_cases u : vacancy s a r k x
  · exact restored_at h b hk u
  obtain ⟨i,l,p⟩ := s.frame_has hk g
  have w : ¬paired h k x := fun f => e ⟨f,u⟩
  rw [paired_at h l p] at w
  have z : finalChart h k (i+1) ≠ .off := by
    unfold finalChart Board.updated alter
    split
    · simp
    exact ((row h k).active _).mpr (by simpa using w)
  apply b k hk (i+1) l
  have d := Job.holds z (color k) (pathAt s k (i+1))
  rwa [path_start,s.at_end,p] at d

theorem displaced_at {B : Finset Site} (b : pays s (finalChart h) B)
    (hk : k ≤ s.last) (g : s.inner k x) (e : lost h k x) (d : s.lookup oneNext a r k x) :
    displaced k x ∈ B := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  have t := (paired_at h l p).mp e.1
  rw [Line.used,Bool.and_eq_true,Bool.not_eq_true'] at t
  have q : (row h k).n = s.size k := sized h (order h) hk
  have y : Scan.gap (row h k).a (i+1) = 1 := by
    rw [s.lookup_eq h hk g.1 l p,oneNext,decide_eq_true_eq,add_assoc] at d
    exact (at_gap h (order h) hk (internal hk g p)).trans d
  have u : ¬changes s a r k i := fun f => e.2 (p ▸ f.2.2)
  have j : finalChart h k i = .two .save := by
    rw [finalChart,Board.updated,alter,ite_eq_right u]
    change (row h k).job i = _
    simp [Line.job,q,t.1,t.2,l.ne,Line.double,y]
  apply b k hk i l.le
  rw [j,Job.report,Duo.more]
  apply mem_union_right
  simp [knob,pathAt,p,axis_plus (face k),displaced,later]

end Release
end
end HP3D.Lower.Patch
