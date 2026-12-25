module

public import HP3D.Repaid

/-! A physical owner transfers exactly the loan identified by the matching, provided its successor is not a miss. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
namespace Release

/-- True means the assigned zero precedes the owner. -/
def give (back : Bool) : Profile.Test := fun a i =>
  decide (2 ≤ Scan.gap a i) && Scan.used (Scan.left a) i &&
  decide (Scan.left a i = back) && !Profile.missed a (i+1)

def dest (b : Bool) (i : ℕ) : ℤ := if b then (i:ℤ)-1 else (i:ℤ)+1

variable {s : Slide} {a : Gaps} {r k i : ℕ} {x : ℤ}

theorem booked {w : Gaps} {n : ℕ} (l : 0 < i) (b : Bool) :
    (2 ≤ Scan.gap w (n+i) ∧ Scan.used (Scan.left w) (n+i)) ∧
      assigned (Scan.left w) n i = dest b i ↔
    (2 ≤ Scan.gap w (n+i) ∧ Scan.used (Scan.left w) (n+i)) ∧ Scan.left w (n+i) = b := by
  refine and_congr_right fun h => ?_
  rw [assigned,ite_eq_left h.2,Scan.mate,dest]
  cases p : Scan.left w (n+i) <;> cases b <;> simp <;> omega

variable (h : r+s.len ≤ a.length)

theorem uncut (hk : k ≤ s.last) (v : i+1 < s.size k) :
    (line h quiet k).spare i ↔
      2 ≤ Scan.gap (ambient a k) (s.offset a r k+i) ∧
        Scan.used (Scan.left (ambient a k)) (s.offset a r k+i) := by
  have l : i < (s.localData a r k).length := by rw [s.local_len h hk]; omega
  have q : i < (requests (s.localData a r k) (s.unmatched a r k)).length := by simpa
  rw [at_row h quiet hk,Line.spare]
  change choose s a r quiet k i = stay ∧
    (∃ t : i < (requests (s.localData a r k) (s.unmatched a r k)).length,
      2 ≤ (requests (s.localData a r k) (s.unmatched a r k))[i]'t) ↔ _
  have e : choose s a r quiet k i = stay := by simp [choose,quiet]
  rw [and_iff_right e,exists_prop_of_true q,requests_get,(acquired h hk).get,
    asking,(acquired h hk).mask _ l,s.local_len h hk,decide_eq_true v,Bool.and_true]
  simp only [Profile.missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  split_ifs <;> grind

theorem gives_iff (hk : k ≤ s.last) (a₀ : s.active k)
    (p : (s.frame k).port i = x) (u : s.band x)
    (lo : 0 < i) (hi : i+2 < s.size k) (b : Bool) :
    (owner h k i ∧ (line h quiet k).loan i = dest b i) ↔
      s.lookup (give b) a r k x ∧ s.lookup Profile.reserved a r (target k) x = false := by
  have g := uncut (i:=i) h hk (by omega)
  have d := (acquired h hk).mask (i+1) (by rw [s.local_len h hk]; omega)
  rw [owner,g,s.lookup_eq h hk u (by omega) p,asking,d,decide_eq_true hi,
    Bool.and_true,p,Released,at_row h quiet hk]
  have t : (indexed h quiet k hk).loan i = assigned
      (Scan.left (ambient a k)) (s.offset a r k) i := rfl
  rw [t]
  simp only [give,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← add_assoc,
    hk,a₀,u,true_and]
  have w := booked (w:=ambient a k) (n:=s.offset a r k) lo b
  tauto

end Release
end
end HP3D.Lower.Patch
