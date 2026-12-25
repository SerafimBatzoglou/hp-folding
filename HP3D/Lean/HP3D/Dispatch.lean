module

public import HP3D.PatchSheet

/-! Compile decisions to row jobs. An unresolved request is
paired with its successor unless already consumed. A matched
owner may use a transverse replacement for its assigned zero. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier

inductive Mode | stay | cross | over | lifted deriving DecidableEq
open Mode

structure Line where
  a : Gaps
  m : ℕ
  loan : ℕ → ℤ
  mode : ℕ → Mode
  ready : Ready a m
  alloc : Allocation (requests a m) loan
  long : ∀ i (l : i < a.length), mode i ≠ stay → 2 ≤ a[i]

namespace Line
variable (w : Line)

def n := w.a.length
def miss (i : ℕ) := asking w.n w.m i
def deniedAt (i : ℕ) := w.miss i && decide (w.mode i = stay)
def used : ℕ → Bool
  | 0 => false
  | i+1 => w.deniedAt i && !used i

def extra (i : ℕ) : Solo :=
  match w.mode i with
  | stay => if w.loan i = (i:ℤ)-1 then .back else .front
  | cross => .away
  | over => .shift
  | lifted => .lift

def single (i m : ℕ) : Solo := if m = 0 then .empty else if m = 1 then .one else w.extra i
def double (n : ℕ) : Duo := if n = 1 then .save else .skip

def job (i : ℕ) : Job :=
  if w.used i then .off else if i = w.n then .stop else
    if w.deniedAt i then .two (double (Scan.gap w.a (i+1)))
    else .one (w.single i (Scan.gap w.a i))

theorem accept (i m : ℕ) : (w.single i m).accepts m := by
  by_cases g : m = 0
  · simp [single,g,Solo.accepts]
  by_cases b : m = 1
  · simp [single,b,Solo.accepts]
  simp only [single,ite_eq_right g,ite_eq_right b,extra]
  have u : 2 ≤ m := by omega
  cases w.mode i <;> try exact u
  change (if w.loan i = (i:ℤ)-1 then Solo.back else Solo.front).accepts m
  split <;> exact u

theorem active (i : ℕ) : w.job i ≠ .off ↔ w.used i = false := by
  unfold job; split_ifs <;> simp_all

variable {w} {i : ℕ}

theorem denied_info (d : w.deniedAt i) :
    ∃ r : i+1 < w.a.length, 2 ≤ w.a[i] ∧ 0 < w.a[i+1] := by
  rw [deniedAt,Bool.and_eq_true,miss,asking,n,Bool.and_eq_true,decide_eq_true_eq] at d
  exact ⟨d.1.2,w.ready.long i (by omega) d.1.1,w.ready.next i d.1.2 d.1.1⟩

theorem used_lt (d : w.used i) : i < w.n := by
  cases i
  · contradiction
  rw [used,Bool.and_eq_true] at d
  exact (denied_info d.1).choose

theorem at_end (w : Line) : w.job w.n = .stop := by
  have h : ¬w.used w.n := fun g => (Nat.lt_irrefl _) (used_lt g)
  simp [job,h]

theorem at_pair (d : w.deniedAt i) (u : w.used i = false) :
    w.used (i+1) = true ∧ w.used (i+2) = false := by
  have g : w.used (i+1) = true := by rw [used,d,u]; rfl
  exact ⟨g,by rw [used,g]; simp⟩

theorem plan (w : Line) : Plan w.a w.job := by
  refine ⟨(w.active _).2 rfl,w.at_end,?_⟩
  intro i l g
  have u := (w.active i).mp g
  have e : i ≠ w.n := l.ne
  by_cases d : w.deniedAt i
  · obtain ⟨r,x,v⟩ := denied_info d
    obtain ⟨b,c⟩ := at_pair d u
    refine .inr ⟨double w.a[i+1],by simp [job,u,e,d,Scan.gap,r],r,⟨x,?_⟩,
      by simp [job,b],(w.active _).2 c⟩
    by_cases q : w.a[i+1] = 1 <;> simp [double,q]; omega
  exact .inl ⟨w.single i w.a[i],by simp [job,u,e,d,Scan.gap,l],w.accept _ _,
    (w.active _).2 (by simp [used,d])⟩

theorem extra_loan (l : i < w.a.length) (d : ¬w.deniedAt i)
    (m : 2 ≤ w.a[i]) (h : w.mode i = stay) :
    ∃ k : i < (requests w.a w.m).length, 2 ≤ (requests w.a w.m)[i] := by
  have b : ¬asking w.a.length w.m i := by
    intro g
    exact d (Bool.and_eq_true _ _ |>.mpr ⟨g,decide_eq_true h⟩)
  refine ⟨by simpa,?_⟩
  rw [requests_get,ite_eq_right b]; exact m

end Line
end
end HP3D.Lower.Patch
