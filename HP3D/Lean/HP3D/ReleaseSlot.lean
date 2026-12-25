module

public import HP3D.Reroute

/-! Release every assigned zero whose owner has a free transverse
target and has no following request. The eligibility test does
not depend on the new instructions for unmatched longs. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Mode Slide

variable {s : Slide} {a : Gaps} {r k j i : ℕ} {x : ℤ}
namespace Release

def quiet : Control := fun _ _ => stay

theorem independent (h : r+s.len ≤ a.length) (c d : Control) (hk : k ≤ s.last)
    (e : (line h c k).spare i) : (line h d k).spare i := by
  obtain ⟨_,_,u⟩ := Line.spare_info e
  rw [at_row h c hk] at u e
  rw [at_row h d hk]
  refine ⟨?_,e.2⟩
  rw [Line.miss,show (indexed h c k hk).n = s.size k from s.local_len h hk] at u
  change asking (s.size k) (s.unmatched a r k) i = false at u
  change choose _ _ _ _ _ _ = _
  simp [choose,u]

def owner (h : r+s.len ≤ a.length) (k i : ℕ) :=
  k ≤ s.last ∧ (line h quiet k).spare i ∧
  asking (s.size k) (s.unmatched a r k) (i+1) = false ∧
  s.active k ∧ Released s a r k ((s.frame k).port i)

def changeAt (h : r+s.len ≤ a.length) (c : Control) (k : ℕ) : (line h c k).Switch where
  move := owner h k
  allowed _ e := independent h quiet c e.1 e.2.1
  next i e := by
    rw [at_row h c e.1]
    change choose _ _ _ _ _ _ = _
    simp [choose,e.2.2.1]

def relinquished (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  ∃ j < s.size k, (s.frame k).port j = x ∧
    ∃ i, owner h k i ∧ (line h quiet k).loan i = j

theorem zero (h : r+s.len ≤ a.length) (g : relinquished h k x)
    (d : s.band x) :
    s.lookup Profile.reserved a r k x ∧ ¬s.lookup firstD a r k x ∧ ¬s.lookup fresh a r k x := by
  obtain ⟨j,l,p,i,m,b⟩ := g
  have hk := m.1
  obtain ⟨z,u⟩ := booked_at h quiet hk l m.2.1 b
  simp [s.lookup_eq h hk d l p,Profile.reserved,u,firstD,Profile.missed,Scan.miss,z,fresh]

theorem released (h : r+s.len ≤ a.length) (c : Control) (g : relinquished h k x)
    (p : (s.frame k).port j = x) (t : Tier) :
    (changeAt h c k).reroute.free j t := by
  obtain ⟨n,l,b,i,m,e⟩ := g
  have := same_port (b.trans p.symm)
  obtain rfl : n = j := by omega
  apply (changeAt h c k).released (i:=i) m
  · rwa [sized h c m.1]
  rw [at_row h quiet m.1] at e
  rw [at_row h c m.1]; exact e

def grant (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  s.active k ∧ s.band x ∧ s.lookup firstD a r k x ∧ relinquished h (target k) x

def order (h : r+s.len ≤ a.length) : Control := fun k x =>
  if grant h k x then Mode.cross else instructions s a r k x

theorem old_stays (h : r+s.len ≤ a.length) (g : grant h k x) :
    instructions s a r k x = stay := by
  obtain ⟨_,d,_,b⟩ := g
  obtain ⟨v,f,q⟩ := zero h b d
  have z : ¬canLift s a r (target k) x := fun u => f u.1.2.2.1
  have l : ¬canLift s a r k x := fun u => Bool.noConfusion (v.symm.trans u.2.2)
  have y : ¬canPass s a r k x := fun u => q u.2
  simp [instructions,l,y,receives,v,z]

theorem lifts (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :
    order h k x = lifted ↔ instructions s a r k x = lifted := by
  unfold order
  split
  next g => rw [old_stays h g]; simp
  rfl

theorem selective (h : r+s.len ≤ a.length) : Selective s a r (order h) := by
  intro k x v
  unfold order at v
  split at v
  · simp at v
  exact (authorized s a r).select k x v

end Release
end
end HP3D.Lower.Patch
