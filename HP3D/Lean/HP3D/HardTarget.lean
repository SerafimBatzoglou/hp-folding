module

public import HP3D.Vacate

/-! A positive target that is not a fresh single blocks the
request unless lifted. An unpaired first request then forces
one of the two repair jobs. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
namespace Release

def safePos : Profile.Test := fun a i =>
  Profile.positive a i && !firstD a i && !fresh a i
def longStart := bothAt firstD (fun a i => decide (2 ≤ Scan.gap a (i+1)))

variable {s : Slide} {a : Gaps} {r k i : ℕ} {x : ℤ}

theorem start_bits {b : Gaps} {j : ℕ} (e : firstD b j) :
    Profile.positive b j ∧ Profile.reserved b j ∧ fresh b j = false := by
  simp only [firstD,Profile.missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at e
  simp [Profile.positive,Profile.reserved,fresh,show Scan.gap b j ≠ 0 by omega,
    show Scan.gap b j ≠ 1 by omega]

theorem start_info (e : s.lookup firstD a r k x) :
    s.lookup Profile.positive a r k x ∧ s.lookup Profile.reserved a r k x ∧
      s.lookup fresh a r k x = false := by
  unfold lookup Profile.oriented at e ⊢
  by_cases w : odd k = true <;>
    simp only [w,ite_true,Bool.false_eq_true,ite_false,Profile.opposite] at e ⊢ <;>
    exact start_bits e

theorem safe_info (e : s.lookup safePos a r k x) :
    s.lookup Profile.positive a r k x ∧ s.lookup Profile.reserved a r k x ∧
      s.lookup firstD a r k x = false ∧ s.lookup fresh a r k x = false := by
  unfold lookup Profile.oriented at e ⊢
  by_cases w : odd k = true <;>
    simp only [w,ite_true,Bool.false_eq_true,ite_false,Profile.opposite,safePos,
      Bool.and_eq_true,Bool.not_eq_true',Profile.reserved] at e ⊢ <;>
    exact ⟨e.1.1,(Bool.or_eq_true ..).mpr (.inl e.1.1),e.1.2,e.2⟩

theorem zero_not_positive (h : r+s.len ≤ a.length) (g : relinquished h k x) (d : s.band x) :
    s.lookup Profile.positive a r k x = false := by
  obtain ⟨j,l,p,i,m,b⟩ := g
  have z := (booked_at h quiet m.1 l m.2.1 b).1
  simp [s.lookup_eq h m.1 d l p,Profile.positive,z]

theorem blocked_order (h : r+s.len ≤ a.length) (p : s.lookup Profile.positive a r (target k) x)
    (v : s.lookup Profile.reserved a r (target k) x)
    (e : s.lookup fresh a r (target k) x = false)
    (u : ¬canLift s a r (target k) x) : order h k x = stay := by
  have f : ¬grant h k x := fun g =>
    Bool.noConfusion (p.symm.trans (zero_not_positive h g.2.2.2 g.2.1))
  have l : ¬canLift s a r k x := fun g => Bool.noConfusion (v.symm.trans g.2.2)
  simp [order,f,instructions,l,canPass,e,receives,v,u]

theorem safe_stays (h : r+s.len ≤ a.length) (e : s.lookup safePos a r (target k) x) :
    order h k x = stay := by
  obtain ⟨p,v,b,f⟩ := safe_info e
  exact blocked_order h p v f (fun g => Bool.noConfusion (b.symm.trans g.1.2.2.1))

theorem first_stays (h : r+s.len ≤ a.length) (e : s.lookup firstD a r (target k) x)
    (d : s.lookup Profile.reserved a r (target (target k)) x) : order h k x = stay := by
  obtain ⟨p,v,f⟩ := start_info e
  exact blocked_order h p v f (fun g => Bool.noConfusion (d.symm.trans g.2.2))

theorem denied_at (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (l : i < s.size k) (p : (s.frame k).port i = x) :
    (row h k).deniedAt i = (s.lookup Profile.missed a r k x && decide (order h k x = stay)) := by
  unfold row
  rw [Line.Switch.denied_eq,Line.deniedAt,Line.miss,sized h (order h) hk,at_row h _ hk]
  change (asking (s.size k) (s.unmatched a r k) i &&
    decide (choose s a r (order h) k i = stay)) = _
  simp only [choose,ask_lookup h hk g.1 l p,internal hk g p,decide_true,
    Bool.and_true,p]
  cases s.lookup Profile.missed a r k x <;> simp

theorem first_job (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (l : i < s.size k) (p : (s.frame k).port i = x) (e : s.lookup firstD a r k x)
    (u : order h k x = stay) :
    (row h k).job i = .two (if s.lookup oneNext a r k x then .save else .skip) := by
  have q : s.lookup Profile.missed a r k x := by
    rw [s.lookup_eq h hk g.1 l p,firstD,Bool.and_eq_true] at e
    rw [s.lookup_eq h hk g.1 l p]; exact e.1
  have b : (row h k).used i = false := by
    rw [row,Line.Switch.used_eq]; exact clear_before h hk g.1 l p e
  have d : (row h k).n = s.size k := sized h (order h) hk
  have y : Scan.gap (row h k).a (i+1) = Scan.gap (ambient a k) (s.offset a r k+i+1) := by
    rw [add_assoc]; exact at_gap h (order h) hk (internal hk g p)
  simp [Line.job,b,d,l.ne,denied_at h hk g l p,q,u,Line.double,y,s.lookup_eq h hk g.1 l p,oneNext]

end Release
end
end HP3D.Lower.Patch
