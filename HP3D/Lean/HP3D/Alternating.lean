module

public import HP3D.Host

/-! Physical sheet with alternating orders. The retained credit
includes every H moved to a tip in a single-partner repair. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset

variable (s : Slide)

def unmatched (a : Gaps) (r k : ℕ) :=
  Scan.word (ambient a k) (Scan.left (ambient a k)) >>> s.offset a r k

def allowAt (a : Gaps) (r k i : ℕ) :=
  s.permit (s.lookup Profile.reserved a r) k ((s.frame k).port i)

def residual (a : Gaps) (r k : ℕ) :=
  denied (s.size k) (s.unmatched a r k) (s.allowAt a r k)

def claims (a : Gaps) (r k : ℕ) :=
  (s.frame k).takeWith (s.localData a r k) (s.unmatched a r k)
    (assigned (Scan.left (ambient a k)) (s.offset a r k)) (s.allowAt a r k)

variable {s} {a : Gaps} {r k : ℕ}

theorem acquired (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    Inherit (ambient a k) (s.localData a r k) (s.offset a r k) (s.unmatched a r k) :=
  inherit_segment (s.offset_ok h hk)

theorem within_house (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    region (s.frame k).pointAt (s.claims a r k) (s.size k) ⊆
      s.house (s.lookup Profile.reserved a r) k := by
  have b := s.local_len h hk
  rintro p (⟨i,l,rfl⟩|⟨i,l,v|⟨_,t,z⟩⟩)
  · exact .inl (s.frame_spine l)
  · obtain ⟨j,d⟩ := (s.frame k).use_slot v
    have e := d
    rw [Row.owns,s.frame_y,s.frame_z] at e
    refine .inr (local_guest hk e ?_)
    intro f
    obtain ⟨i',l',w⟩ := s.frame_has hk f
    rw [s.lookup_eq h hk f l' w]
    exact (acquired h hk).booked _ (by omega) (by omega) v
      (by unfold Row.owns; rw [w]; exact d)
  rw [Row.across,s.frame_y,s.frame_z] at z
  exact .inr (away_guest z t)

def checked (s : Slide) (a : Gaps) (r k : ℕ) (B : Finset Site) :=
  ∀ i ≤ s.size k, (s.frame k).keep (s.localData a r k) (s.residual a r k) i ⊆ B

theorem alternating (h : r+s.len ≤ a.length) :
    ∃ B, s.Build (Profile.segment a r s.len) (s.house (s.lookup Profile.reserved a r)) B ∧
      ∀ k ≤ s.last, s.checked a r k (B k) := by
  have one (k : ℕ) (hk : k ≤ s.last) :
      ∃ B, Placed (s.contents (Profile.segment a r s.len) k)
        (s.house (s.lookup Profile.reserved a r) k)
        ((s.row k).pointAt 0) ((s.row k).pointAt (s.size k)) (7*s.size k) B ∧
        s.checked a r k B := by
    have b := s.local_len h hk
    have d : Ready (s.localData a r k) (s.unmatched a r k) := scan_ready (s.offset_ok h hk)
    obtain ⟨B,p,w⟩ := ((s.frame k).with_spares d (acquired h hk).alloc (s.allowAt a r k)).assemble
    rw [b] at p w
    exact ⟨B,s.to_chain h hk (p.mono (within_house h hk) (by omega) (Subset.refl _)),w⟩
  choose! B p w using one
  exact ⟨B,⟨Profile.size h,p,fun k _ => s.house_ok _ k,
    fun _ _ e _ _ => house_apart e.ne⟩,w⟩

end HP3D.Lower.Slide
