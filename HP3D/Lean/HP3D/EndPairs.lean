module

public import HP3D.EndPolicy

/-! An additional terminal crossing can only suppress its own pair. The next position has no denied request. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

variable (h : r+s.len ≤ a.length)

theorem denied (hk : k ≤ s.last) (i : ℕ) :
    (row h k).deniedAt i = true ↔ (Release.row h k).deniedAt i = true ∧
      ¬extension h k ((s.frame k).port i) := by
  rw [row,Release.row,Line.Switch.denied_eq,Line.Switch.denied_eq,
    Line.deniedAt,Line.deniedAt,Line.miss,Line.miss,sized h _ hk,sized h _ hk,
    at_row h _ hk,at_row h _ hk]
  simp only [indexed,choose,policy,Bool.and_eq_true]
  split_ifs <;> simp_all

theorem boundary (hk : k ≤ s.last) (p : (s.frame k).port i = x)
    (e : extension h k x) :
    (Release.row h k).deniedAt (i+1) = false := by
  have l := internal hk e.1.1 p
  have u : (s.frame k).port (i+1:ℕ) = later k x := by rw [s.next_port,p]; rfl
  rcases e.1.2.2.2.2 with d|f
  case inr =>
    have q : receives s a r k (later k x) := ⟨e.1.2.1,e.1.1.2,.inl f⟩
    have t : Release.order h k (later k x) ≠ stay := by
      simp [Release.order,instructions,q]
      split_ifs <;> simp
    rw [Release.row,Line.Switch.denied_eq,Line.deniedAt,Line.miss,
      sized h _ hk,at_row h _ hk]
    simp only [indexed,choose,u]
    split <;> simp_all
  have v := ask_lookup h hk e.1.1.2 l u
  rw [after_eq h hk e.1.1,d,Bool.false_and] at v
  rw [Release.row,Line.Switch.denied_eq,Line.deniedAt,Line.miss,
    sized h _ hk,at_row h _ hk]
  change (asking _ (s.unmatched a r k) _ && _) = false
  rw [v]; rfl

theorem used (hk : k ≤ s.last) (i : ℕ) :
    (row h k).used (i+1) = true ↔ (Release.row h k).used (i+1) = true ∧
      ¬extension h k ((s.frame k).port i) := by
  induction i with
  | zero => simp [Line.used,denied h hk]
  | succ i ih =>
    by_cases g : extension h k ((s.frame k).port i)
    · have z := boundary h hk rfl g
      conv_rhs => lhs; rw [Line.used]
      rw [Line.used]
      simp [denied h hk,z]
    have p := Bool.eq_iff_iff.mpr (ih.trans (and_iff_left g))
    conv_rhs => lhs; rw [Line.used]
    rw [Line.used,p,Bool.and_eq_true,Bool.and_eq_true,denied h hk]
    tauto

theorem job_pair (hk : k ≤ s.last) (q : s.inner k x)
    (l : i < s.size k) (p : (s.frame k).port i = x) (v : Release.paired h k x)
    (f : ¬extension h k x) :
    (row h k).job i = .two (if s.lookup oneNext a r k x then .save else .skip) := by
  have b := (Release.paired_at h l p).mp v
  have n := (used h hk i).mpr ⟨b,by rwa [p]⟩
  rw [Line.used,Bool.and_eq_true,Bool.not_eq_true'] at n
  have d : (row h k).n = s.size k := sized h (policy h) hk
  have y : Scan.gap (row h k).a (i+1) = Scan.gap (ambient a k) (s.offset a r k+i+1) := by
    rw [add_assoc]; exact at_gap h (policy h) hk (internal hk q p)
  simp [Line.job,n.1,n.2,d,l.ne,Line.double,y,s.lookup_eq h hk q.1 l p,oneNext]

end Endcap
end
end HP3D.Lower.Patch
