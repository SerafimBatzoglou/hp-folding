module

public import SquareHP.TimedArms

/-! Accumulated support on reaching arm t. Includes connector
    t, and includes arms strictly before t. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) (T : Regions) {t : ℕ}

def reached (t : ℕ) (p : Site) :=
  (∃ j, j < t ∧ T (row j) p) ∨ (∃ k, k ≤ t ∧ B.connector k p)

def leaving (t : ℕ) (p : Site) := B.reached T t p ∨ T (row t) p

theorem reached_more (p : Site) (h : B.leaving T t p) : B.reached T (t+1) p := by
  rcases h with (⟨j,a,b⟩|⟨k,a,b⟩)|u
  · exact .inl ⟨j,by omega,b⟩
  · exact .inr ⟨k,by omega,b⟩
  exact .inl ⟨t,by omega,u⟩

namespace Rows
variable {B T} {v : Positions} (r : B.Rows v T)
include r

theorem entry_meeting (ht : t < 21) (p : Site) (h : B.reached T t p) (w : T (row t) p) :
    p = B.armIn t := by
  rcases h with ⟨j,a,b⟩|⟨k,a,b⟩
  · exact (a.ne (r.different (a.trans ht) ht b w)).elim
  rcases r.seam ht (a.trans ht.le) w b with ⟨_,e⟩|⟨e,_⟩
  · exact e
  omega

theorem exit_meeting (ht : t < 21) (p : Site) (h : B.leaving T t p)
    (w : B.connector (t+1) p) : p = B.armOut t := by
  rcases h with (⟨j,a,b⟩|⟨k,a,b⟩)|u
  · have := r.seam (a.trans ht) ht b w
    omega
  · have := B.connector_exclusive (a.trans ht.le) ht b w
    omega
  exact ((r.seam ht ht u w).resolve_left (by intro e; omega)).2

end Rows
end SquareHP.Rails.Size.Program
