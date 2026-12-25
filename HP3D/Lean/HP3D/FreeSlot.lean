module

public import HP3D.Booking

/-! Partition the exterior into home and visiting uses. A full
home row can receive many visits while itself making visits. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset

variable (s : Slide)

def home (a : Gaps) (r k : ℕ) : Set Cell :=
  {p | ∃ x, p ∈ slot x (color k) (level k) ∧
    (s.band x → Profile.reserved a (s.read r k x))}

def visit (a : Gaps) (r k : ℕ) : Set Cell :=
  {p | ∃ x, p ∈ slot x (color k) (targetZ k) ∧ s.allowed a r k x}

def zone (a : Gaps) (r k : ℕ) := s.spine k ∪ (s.home a r k ∪ s.visit a r k)

variable {s} {a : Gaps} {r k l : ℕ} {p : Cell}

theorem home_visit (u : p ∈ s.home a r k) (v : p ∈ s.visit a r l) : False := by
  obtain ⟨x,h,f⟩ := u
  obtain ⟨y,g,t⟩ := v
  obtain ⟨e,b,w⟩ := s.allow t
  obtain ⟨_,i,j,_⟩ := s.target_ok e
  obtain ⟨rfl,c,d⟩ := slot_unique h g
  have z := unique (c.trans j.symm) (d.trans i.symm)
  rw [← z,f b] at w; contradiction

theorem home_unique (u : p ∈ s.home a r k) (v : p ∈ s.home a r l) : k = l := by
  obtain ⟨_,h,_⟩ := u
  obtain ⟨_,g,_⟩ := v
  obtain ⟨_,c,d⟩ := slot_unique h g
  exact unique c d

theorem visit_unique (u : p ∈ s.visit a r k) (v : p ∈ s.visit a r l) : k = l := by
  obtain ⟨_,h,_⟩ := u
  obtain ⟨_,g,_⟩ := v
  obtain ⟨_,c,d⟩ := slot_unique h g
  unfold targetZ at d
  rw [c] at d
  exact unique c (by omega)

theorem room_ok (s : Slide) (a : Gaps) (r : ℕ) (hk : k ≤ s.last) :
    s.zone a r k ⊆ s.room k := by
  rintro p (u|⟨x,v,_⟩|⟨x,v,t⟩)
  · exact .inl u
  · exact .inr ⟨by rw [v.2.1]; exact s.good_level hk,.inl (slot_outside _ _ _ p v)⟩
  exact .inr ⟨by rw [v.2.1]; exact (s.allow t).1,.inl (slot_outside _ _ _ p v)⟩

theorem central_free (u : p ∈ s.spine k) (v : p ∈ s.home a r l ∪ s.visit a r l) :
    False := by
  have c := (s.inner_info u).1
  have := face k
  rcases v with ⟨_,w,_⟩|⟨_,w,_⟩ <;> have := slot_outside _ _ _ _ w <;> omega

theorem apart (e : k ≠ l) (u : p ∈ s.zone a r k) (v : p ∈ s.zone a r l) : False := by
  rcases u with u|u <;> rcases v with v|v
  · obtain ⟨b,c⟩ := s.inner_info u
    obtain ⟨d,f⟩ := s.inner_info v
    exact e (unique (b.symm.trans d) (c.symm.trans f))
  · exact central_free u v
  · exact central_free v u
  rcases u with u|u <;> rcases v with v|v
  · exact e (home_unique u v)
  · exact home_visit u v
  · exact home_visit v u
  exact e (visit_unique u v)

def permission (s : Slide) (a : Gaps) (r k i : ℕ) :=
  s.allowed a r k ((s.row k).port i)

def reserve (s : Slide) (a : Gaps) (r k : ℕ) :=
  (s.row k).takeWith (s.data a r k) (s.localMask a r k)
    (assigned (Scan.left a) (s.source r k)) (s.permission a r k)

theorem covers (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    region (s.row k).pointAt (s.reserve a r k) (s.data a r k).length ⊆ s.zone a r k := by
  have z := s.data_len h hk
  rintro p (⟨i,b,d⟩|⟨i,b,v|⟨_,u,q⟩⟩)
  · exact .inl ⟨i,by omega,d⟩
  · obtain ⟨j,t⟩ := (s.row k).use_slot v
    refine .inr (.inl ⟨(s.row k).port j,t,?_⟩)
    intro c
    obtain ⟨w,q,e⟩ := s.port_has hk c
    rw [s.read_port hk r c e]
    exact (s.inherit_data h hk).booked _ b (by omega) v
      (by unfold Row.owns; rw [e]; exact t)
  exact .inr (.inr ⟨_,q,u⟩)

def kept (s : Slide) (a : Gaps) (r k : ℕ) (B : Finset Site) :=
  ∀ i ≤ s.size k, site ((s.row k).pointAt i) ∉ B →
    ∃ j, i = j+1 ∧ Profile.missed a (s.source r k+j) ∧ s.permission a r k j = false

theorem build_rows (h : r+s.len ≤ a.length) :
    ∃ B, s.Build (Profile.segment a r s.len) (s.zone a r) B ∧
      ∀ k ≤ s.last, s.kept a r k (B k) := by
  have row_exists (k : ℕ) (hk : k ≤ s.last) :
      ∃ B, Placed (s.contents (Profile.segment a r s.len) k) (s.zone a r k)
        ((s.row k).pointAt 0) ((s.row k).pointAt (s.size k)) (7*s.size k) B ∧
        s.kept a r k B := by
    have g := s.inherit_data h hk
    have d : Ready (s.data a r k) (s.localMask a r k) := scan_ready (s.source_ok h hk)
    have z := s.data_len h hk
    obtain ⟨B,t,f⟩ := (s.row k).placed_with d g.alloc (s.permission a r k)
    rw [s.slice_eq hk,← z]
    refine ⟨B,t.mono (covers h hk) le_rfl (Subset.refl _),?_⟩
    intro i l e
    obtain ⟨j,rfl,v,w⟩ := f i (by omega) e
    rw [g.mask _ (by omega)] at v
    exact ⟨j,rfl,v,w⟩
  choose! B t f using row_exists
  exact ⟨B,⟨Profile.size h,t,fun _ hk => s.room_ok _ _ hk,fun _ _ e _ _ => apart e.ne⟩,f⟩

end HP3D.Lower.Slide
