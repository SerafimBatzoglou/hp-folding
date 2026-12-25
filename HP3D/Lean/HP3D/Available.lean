module

public import HP3D.Control

/-! Three ways a target token can be free. An unreserved column
can be lent in full. A fresh single can lend its top. A lifted
request that cannot be consumed gives up its entire home column. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier Mode
def fresh : Profile.Test := fun a i =>
  decide (Scan.gap a i = 1) && !Profile.reserved a (i-1)

def available (s : Slide) (a : Gaps) (r : ℕ) (c : Control) (k : ℕ) (x : ℤ) (t : Tier) :=
  (s.lookup Profile.reserved a r k x = false) ∨
  (t = top ∧ s.lookup fresh a r k x) ∨
  (s.inner k x ∧ s.lookup firstD a r k x ∧ c k x = lifted)

variable {s : Slide} {a : Gaps} {r k j i : ℕ} {c : Control} {x : ℤ} {t : Tier}

theorem at_gap (h : r+s.len ≤ a.length) (c : Control) (hk : k ≤ s.last)
    (l : j < s.size k) :
    Scan.gap (line h c k).a j = Scan.gap (ambient a k) (s.offset a r k+j) := by
  rw [at_row h c hk]
  change Scan.gap (s.localData a r k) j = _
  have u : j < (s.localData a r k).length := by rwa [s.local_len h hk]
  rw [Scan.gap,List.getElem?_eq_getElem u,Option.getD_some,(acquired h hk).get]

theorem no_spare (h : r+s.len ≤ a.length) (c : Control) (hk : k ≤ s.last)
    (l : j < s.size k) (d : Scan.gap (ambient a k) (s.offset a r k+j) ≠ 0) :
    ∀ i, (line h c k).spare i → (line h c k).loan i ≠ j :=
  fun _ v e => d (booked_at h c hk l v e).1

theorem fresh_quiet (h : r+s.len ≤ a.length) (hk : k ≤ s.last)
    (l : j < s.size k) (f : fresh (ambient a k) (s.offset a r k+j)) :
    (line h c k).used j = false := by
  rw [at_row h c hk]
  cases j
  · rfl
  case succ j =>
    rw [fresh,Bool.and_eq_true,Bool.not_eq_true',← add_assoc,Nat.add_sub_cancel,
      Profile.reserved,Bool.or_eq_false_iff,Profile.positive,decide_eq_false_iff_not,
      not_not] at f
    have u : asking (s.size k) (s.unmatched a r k) j = false := by
      rw [asking,(acquired h hk).mask j (by rw [s.local_len h hk]; omega)]
      simp [Profile.missed,Scan.miss,f.2.1]
    rw [Line.used,Line.deniedAt,Line.miss,
      show (indexed h c k hk).n = s.size k from s.local_len h hk]
    change ((asking _ (s.unmatched a r k) _ && _) && _) = _
    rw [u]; rfl

theorem selected (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (l : j < s.size k) (p : (s.frame k).port j = x)
    (b : s.lookup firstD a r k x) :
    (line h c k).mode j = c k x := by
  rw [at_row h c hk]
  have z : s.lookup Profile.missed a r k x := by
    rw [s.lookup_eq h hk g.1 l p,firstD,Bool.and_eq_true] at b
    rw [s.lookup_eq h hk g.1 l p]; exact b.1
  change choose _ _ _ _ _ _ = _
  simp [choose,ask_lookup h hk g.1 l p,z,internal hk g p,p]

theorem is_free (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.band x)
    (l : j < s.size k) (p : (s.frame k).port j = x)
    (f : available s a r c k x t) :
    (line h c k).free j t := by
  rcases f with d|⟨rfl,d⟩|⟨u,d,m⟩
  · rw [s.lookup_eq h hk g l p,Profile.reserved,Bool.or_eq_false_iff,Profile.positive,
      decide_eq_false_iff_not,not_not] at d
    refine ⟨fun e => ?_,fun _ v b => ?_⟩
    · have := e.1; rw [at_gap h c hk l,d.1] at this; omega
    exact Bool.noConfusion (d.2.symm.trans (booked_at h c hk l v b).2)
  · rw [s.lookup_eq h hk g l p] at d
    have q := fresh_quiet (c:=c) h hk l d
    rw [fresh,Bool.and_eq_true,decide_eq_true_eq] at d
    refine ⟨?_,no_spare h c hk l (by omega)⟩
    simp [Line.localUse,at_gap h c hk l,q,d.1]
  have v := clear_before (c:=c) h hk g l p d
  have b := selected (c:=c) h hk u l p d
  rw [s.lookup_eq h hk g l p,firstD,Profile.missed,Scan.miss,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at d
  exact ⟨by simp [Line.localUse,v,b,m],no_spare h c hk l (by omega)⟩

end
end HP3D.Lower.Patch
