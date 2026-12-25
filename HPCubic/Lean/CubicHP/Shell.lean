module

public import CubicHP.Outlet

/-! A shell of radius R connects one pair of separated outlets at any
sufficiently large length of matching parity. Different pairs have disjoint
regions even though their padding rails have no height bound. -/
@[expose] public section
namespace CubicHP.Ratio.Grid.Outlet

variable {B R T : ℤ} {a b c d : Outlet B} {x : Cell}

theorem meet_head (i : x ∈ a.rise R) (j : x ∈ a.rails R) : x = a.head R := by
  obtain ⟨t,_,le,rfl⟩ := i
  rcases j with ⟨k,e⟩|⟨k,e⟩
  · have p := congrArg a.f.height e
    simp [Face.ray] at p
    rw [show t = R by omega]
    rfl
  have p := congrFun e a.f.c
  simp [Face.ray] at p

theorem meet_bend (i : x ∈ a.rails R) (j : x ∈ a.cross R) : x = a.bend R := by
  obtain ⟨v,p,_,rfl⟩ := j
  rcases i with ⟨k,e⟩|⟨k,e⟩ <;> have q := congrFun e a.f.c <;> simp [Face.ray] at q
  · omega
  rw [← q]
  rfl

theorem avoid_cross (i : x ∈ a.rise R) (j : x ∈ a.cross R) : False := by
  obtain ⟨t,_,_,rfl⟩ := i
  obtain ⟨v,p,_,e⟩ := j
  have q := congrFun e a.f.c
  simp at q
  omega

def rest (a b : Outlet B) (R : ℤ) :=
  (a.cross R ∪ Rim R) ∪ (b.rise R ∪ b.cross R)

theorem rest_reach (a b : Outlet B) (h : B < R) :
    Reach (a.rest b R) (a.bend R) b.tip := by
  have r : b.cross R ∪ Rim R ⊆ a.rest b R := by
    rintro _ (p|p)
    · exact .inr (.inr p)
    exact .inl (.inr p)
  exact ((a.to_corner h).mono Set.subset_union_left).trans
    (((b.to_corner h).symm.mono r).trans ((b.turn h).symm.mono Set.subset_union_right))

theorem rest_inside (a b : Outlet B) (h : B < R) : a.rest b R ⊆ cube R :=
  Set.union_subset (Set.union_subset (a.cross_inside h) (fun _ i => mem_cube.mpr i.1))
    (Set.union_subset (b.rise_inside R) (b.cross_inside h))

theorem boundary (ab : a.Apart b) (h : B < R)
    (i : x ∈ a.rise R ∪ a.rails R) (j : x ∈ a.rest b R) : x = a.bend R := by
  have p := Set.union_subset (a.rise_zone R) (a.rails_zone h) i
  rcases j with (q|q)|q
  · exact i.elim (fun l => (avoid_cross l q).elim) (fun l => meet_bend l q)
  · exact (a.zone_rim p R q).elim
  exact (ab.separate p (Set.union_subset (b.rise_zone R) (b.cross_zone h) q)).elim

def shell (a b : Outlet B) (R : ℤ) := (a.zone ∪ b.zone) ∪ Rim R

theorem shell_inside (h : B < R) (i : x ∈ a.shell b R) (hx : Inside B x) :
    x = a.tip ∨ x = b.tip := by
  rcases i with (p|p)|p
  · exact .inl (p.2.2 hx)
  · exact .inr (p.2.2 hx)
  exact (Rim.outside p h hx).elim

theorem shell_disjoint (h : R ≠ T) (ac : a.Apart c) (ad : a.Apart d)
    (bc : b.Apart c) (bd : b.Apart d)
    (i : x ∈ a.shell b R) (j : x ∈ c.shell d T) : False := by
  rcases i with (p|p)|p <;> rcases j with (q|q)|q
  · exact ac.separate p q
  · exact ad.separate p q
  · exact a.zone_rim p T q
  · exact bc.separate p q
  · exact bd.separate p q
  · exact b.zone_rim p T q
  · exact c.zone_rim q R p
  · exact d.zone_rim q R p
  exact h (Rim.unique p q)

theorem shell_wire (ab : a.Apart b) (h : B < R) {D : Finset Cell}
    (sub : (cube R : Set Cell) ⊆ D) (n : ℕ) (len : 2*D.card < n)
    (par : Aligned a.tip b.tip n) :
    Wire (a.shell b R) a.tip b.tip n (2*D.card+3) := by
  obtain ⟨i,hi,p⟩ := (a.climb h).wire D ((a.rise_inside R).trans sub)
  obtain ⟨j,hj,q⟩ := (a.rest_reach b h).wire D ((a.rest_inside b h).trans sub)
  have middle := par.middle p.aligned q.aligned (by omega)
  have edge : Aligned (a.head R) (a.bend R) 1 := (a.f.step_cross R a.u a.v).aligned
  have odd : (n-i-j)%2 = 1 := by
    unfold Aligned at middle edge
    omega
  have l : Wire (a.rails R) (a.head R) (a.bend R) (n-i-j) 3 :=
    a.f.stretch R a.u a.v odd
  have w := (p.append l (fun _ => meet_head)).append q (fun _ => boundary ab h)
  rw [show i+(n-i-j)+j = n by omega] at w
  refine w.mono ?_ (by omega)
  rintro _ (u|((u|u)|u))
  · exact .inl (.inl (Set.union_subset (a.rise_zone R) (a.rails_zone h) u))
  · exact .inl (.inl (a.cross_zone h u))
  · exact .inr u
  exact .inl (.inr (Set.union_subset (b.rise_zone R) (b.cross_zone h) u))

end CubicHP.Ratio.Grid.Outlet
