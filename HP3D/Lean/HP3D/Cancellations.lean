module

public import HP3D.Residual

/-! The four initial cancellations affect only heads of runs of D.
Every one is an originally blocked request with no preceding repair. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
namespace Release

variable {s : Slide} {a : Gaps} {r k : ℕ} {x : ℤ}

def inbound (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.active k ∧ s.band x ∧ s.lookup firstD a r k x ∧ canLift s a r (target k) x

def cancel (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  canPass s a r k x ∨ inbound s a r k x ∨ grant h k x ∨ vacancy s a r k x

variable (h : r+s.len ≤ a.length)

theorem fresh_reserved (f : s.lookup fresh a r k x) : s.lookup Profile.reserved a r k x := by
  have g (b : Gaps) (j : ℕ) (w : fresh b j) : Profile.reserved b j := by
    rw [fresh,Bool.and_eq_true,decide_eq_true_eq] at w
    simp [Profile.reserved,Profile.positive,w.1]
  unfold lookup Profile.oriented at f ⊢
  by_cases w : odd k = true <;>
    simp only [w,ite_true,Bool.false_eq_true,ite_false,Profile.opposite] at f ⊢ <;>
    exact g _ _ f

theorem head_info (c : cancel h k x) :
    s.active k ∧ s.band x ∧ s.lookup firstD a r k x ∧
      s.lookup Profile.reserved a r (target k) x := by
  rcases c with ⟨⟨u,v,y,_⟩,f⟩|⟨u,v,y,m⟩|⟨u,v,y,g⟩|⟨v,u,_,d,b,_⟩
  · exact ⟨u,v.1,y,fresh_reserved f⟩
  · exact ⟨u,v,y,(start_info m.1.2.2.1).2.1⟩
  · exact ⟨u,v,y,(zero h g v).1⟩
  rw [lead,ite_eq_left rfl,lookup_both,Bool.and_eq_true] at d
  rw [longStart,lookup_both,Bool.and_eq_true] at b
  exact ⟨u,v.1,d.1,(start_info b.1).2.1⟩

theorem at_head (hk : k ≤ s.last) (c : cancel h k x) :
    s.blocked a r k x ∧ ¬lost h k (earlier k x) := by
  obtain ⟨d,g,f,v⟩ := head_info h c
  obtain ⟨i,l,p⟩ := s.frame_has hk g
  have u : (row h k).used i = false := by
    rw [row,Line.Switch.used_eq]; exact clear_before h hk g l p f
  rw [blocked_band _ _ d g]
  refine ⟨(Bool.and_eq_true ..).mpr ⟨?_,v⟩,fun z => ?_⟩
  · rw [s.lookup_eq h hk g l p,firstD,Bool.and_eq_true] at f
    rw [s.lookup_eq h hk g l p]; exact f.1
  exact Bool.noConfusion (u.symm.trans ((paired_before h l p).mp z.1))

theorem cancelled_iff (d : s.active k) (b : s.band x) :
    residual h k x = true ↔ s.blocked a r k x ∧ ¬cancel h k x := by
  have g : canLift s a r k x → s.lookup Profile.reserved a r (target k) x = false :=
    fun u => u.2.2
  simp only [residual,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,blocked_band _ _ d b,cancel,inbound,d,b,true_and]
  by_cases r1 : s.lookup Profile.reserved a r (target k) x
  · have l : ¬canLift s a r k x := fun u => Bool.noConfusion (r1.symm.trans (g u))
    simp [order,instructions,l,receives,r1,d,b]
    split_ifs <;> simp_all
  have t : receives s a r k x := ⟨d,b,.inl (by simpa using r1)⟩
  simp [r1,order,instructions,t]
  split_ifs <;> simp

theorem later_kept (hk : k ≤ s.last) (g : s.inner k x) (v : lost h k x) :
    ¬lost h k (later k x) := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  have u := (paired_at h l p).mp v.1
  have z : (s.frame k).port (i+1:ℕ) = later k x := by rw [s.next_port,p]; rfl
  intro m
  have q := (paired_at h (internal hk g p) z).mp m.1
  rw [Line.used,u] at q; simp at q

end Release
end
end HP3D.Lower.Patch
