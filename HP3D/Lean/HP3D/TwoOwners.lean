module

public import HP3D.GiveBack

/-! The two possible owners of a released zero have disjoint tests. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide
namespace Release
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x : ℤ}

def transfers (s : Slide) (a : Gaps) (r k : ℕ) (b : Bool) (x : ℤ) :=
  s.lookup (give b) a r k x ∧ s.lookup Profile.reserved a r (target k) x = false

theorem space (hk : k ≤ s.last) (v : s.inner k (earlier k (earlier k x)))
    (t : s.inner k (later k (later k x))) :
    ∃ i : ℕ, 0 < i ∧ i+4 < s.size k ∧ (s.frame k).port (i+1:ℕ) = x := by
  obtain ⟨i,_,p⟩ := s.frame_has hk v.1
  have f : (s.frame k).port (i+1+1:ℕ) = x := by
    rw [s.next_port,s.next_port,p]
    simp [earlier]
  have e : (s.frame k).port (i+1+1+1:ℕ) = later k x := by rw [s.next_port,f]; rfl
  have u : (s.frame k).port (i+1+1+1+1:ℕ) = later k (later k x) := by
    rw [s.next_port,e]; rfl
  exact ⟨i+1,by omega,internal hk t u,f⟩

theorem two_owners (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (v : s.active k)
    (lo : 0 < i) (hi : i+4 < s.size k) (p : (s.frame k).port (i+1:ℕ) = x)
    (b : s.band (earlier k x)) (c : s.band (later k x)) :
    let l := transfers s a r k false (earlier k x)
    let u := transfers s a r k true (later k x)
    (relinquished h k x ↔ l ∨ u) ∧ (l → ¬u) := by
  have f : (s.frame k).port i = earlier k x := by
    rw [← p,s.next_port,earlier,sub_add_cancel]
  have g : (s.frame k).port (i+2:ℕ) = later k x := by rw [s.next_port,p]; rfl
  have l := gives_iff h hk v f b lo (by omega) false
  have u := gives_iff h hk v g c (by omega) hi true
  have y : dest false i = ((i+1:ℕ):ℤ) := by simp [dest]
  have z : dest true (i+2) = ((i+1:ℕ):ℤ) := by simp [dest]; omega
  rw [y] at l
  rw [z] at u
  dsimp only [transfers]
  rw [← l,← u]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨j,_,q,m,d,r⟩
    have := same_port (p.trans q.symm)
    obtain rfl : j = i+1 := by omega
    obtain ⟨_,e,t⟩ := d.2.1
    have g := (line h quiet k).alloc.near m e t
    rcases (show m = i ∨ m = i+2 by omega) with rfl|rfl
    · exact .inl ⟨d,r⟩
    exact .inr ⟨d,r⟩
  · rintro (a|a)
    · exact ⟨i+1,by omega,p,i,a⟩
    exact ⟨i+1,by omega,p,i+2,a⟩
  rintro ⟨d,r⟩ ⟨o,j⟩
  obtain ⟨_,e,t⟩ := d.2.1
  obtain ⟨_,e',t'⟩ := o.2.1
  have := (line h quiet k).alloc.unique _ e t _ e' t' (r.trans j.symm)
  omega

end Release
end
end HP3D.Lower.Patch
