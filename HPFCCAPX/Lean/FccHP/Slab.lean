module

public import FccHP.Sweep

/-! The local slab from Section 2 of STRIPS. The geometry and both
heights are conclusions about the returned fold of the input word. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x d v p q : Site} {R T N : ℕ} {l u : ℤ → ℤ}

structure Slab (f : Fold w) (x d v p q : Site) (N : ℕ) (l u : ℤ → ℤ) : Prop where
  frame : Frame d v p q
  clean : f.Clean (3*N+6) x
  low0 : l 0 = -1 ∨ l 0 = -2
  high0 : u 0 = 1
  low : Slope l
  high : Slope u
  columns : ∀ z j, Small N z → Small N j →
    f.Column d (grid x d v p z j) (l z) (u z)

theorem Slab.gap (a : f.Slab x d v p q N l u) {z : ℤ} (h : Small N z) :
    l z+1 ≤ u z ∧ u z ≤ l z+3 := (a.columns z 0 h (by unfold Small; omega)).width

theorem Region.assemble (a : f.Region R T d x) (b : Frame d v p q)
    (room : 3*N+4 ≤ R) (l0 : l 0 = -1 ∨ l 0 = -2) (u0 : u 0 = 1)
    (ls : Slope l) (us : Slope u)
    (lo : ∀ z j, Small N z → Small N j → f.Exit (-d) (grid x d v p z j (l z)))
    (hi : ∀ z j, Small N z → Small N j → f.Exit d (grid x d v p z j (u z))) :
    f.Slab x d v p q N l u := by
  refine ⟨b,a.clean.shrink (by omega),l0,u0,ls,us,?_⟩
  intro z j hz hj
  have finish (r : ℤ) (h : Small N r) (g : l r ≤ u r ∧ u r ≤ l r+4) :
      f.Column d (grid x d v p r j) (l r) (u r) := by
    apply a.fill (grid_normal x d v p r j) _ g (lo r j h hj) (hi r j h hj)
    intro i m n t k
    have vl := ls.control (by unfold Small; omega) h
    have vu := us.control (by unfold Small; omega) h
    have vi : Small (N+2) i := by unfold Small at *; omega
    exact box_mono (box_add (b.grid_box x h hj vi) k) (by omega)
  have walk (n : ℕ) (m : n ≤ N) :
      f.Column d (grid x d v p n j) (l n) (u n) ∧
      f.Column d (grid x d v p (-(n : ℤ)) j) (l (-n)) (u (-n)) := by
    induction n with
    | zero =>
      have initial := finish 0 (by unfold Small; omega) (by omega)
      simpa only [Nat.cast_zero,neg_zero] using And.intro initial initial
    | succ n ih =>
      obtain ⟨left,right⟩ := ih (by omega)
      have prev := left.width
      have back := right.width
      rw [Nat.cast_succ]
      constructor
      · apply finish _ (by unfold Small; omega)
        have e := ls n
        have k := us n
        omega
      · apply finish _ (by unfold Small; omega)
        have e := ls (-(n+1 : ℤ))
        have k := us (-(n+1 : ℤ))
        rw [show -(n+1 : ℤ)+1 = -(n : ℤ) by omega] at e k
        omega
  unfold Small at hz
  by_cases k : 0 ≤ z
  · have t := (walk z.toNat (by omega)).1
    rwa [Int.toNat_of_nonneg k] at t
  · have t := (walk (-z).toNat (by omega)).2
    rwa [Int.toNat_of_nonneg (by omega),neg_neg] at t

theorem Region.slab (a : f.Region R T d x) (b : Frame d v p q) (room : 3*N+4 ≤ R)
    (r : f.RunAt d x) : ∃ l u, f.Slab x d v p q N l u := by
  obtain ⟨u,u0,us,hi⟩ := a.face b (N := N) (by omega) (i := 1) (by unfold Small; decide)
    (by rw [one_zsmul]; exact r.2.1)
  obtain ⟨i,k,h⟩ : ∃ i : ℤ, (i = -1 ∨ i = -2) ∧ f.Exit (-d) (x+i • d) := by
    rcases r.2.2 with e|e
    · exact ⟨-1,.inl rfl,by rw [neg_zsmul,one_zsmul,← sub_eq_add_neg]; exact e⟩
    · refine ⟨-2,.inr rfl,?_⟩
      rw [show (-2 : ℤ) = -1 + -1 by decide,add_zsmul,neg_zsmul,one_zsmul,
        show x + (-d + -d) = x-d-d by abel]
      exact e.2
  obtain ⟨l,l0,ls,lo⟩ := a.lower_face b (N := N) (by omega) (i := i)
    (by unfold Small; omega) h
  exact ⟨l,u,a.assemble b room (by omega) u0 ls us lo hi⟩

theorem center_slab {i : Idx w} (a : Center i) (lo : 15390 ≤ R)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (out : f.pos i ∉ f.stripZone ((prefixSeeds w 512).image f.pos) R T) :
    ∃ d v p q l u, f.Region R T d (f.pos i) ∧ f.Slab (f.pos i) d v p q N l u := by
  obtain ⟨d,h,k⟩ := center_run a lo le out
  obtain ⟨c,m⟩ := stripZone_clean out
  have g : f.Region R T d (f.pos i) :=
    ⟨by omega,h,c.shrink (by omega),fun _ j => m _ (box_mono j (by omega))⟩
  obtain ⟨v,p,q,b⟩ := Frame.exists_frame h.normal
  obtain ⟨l,u,r⟩ := g.slab b room k
  exact ⟨d,v,p,q,l,u,g,r⟩

/-- A square of (2N+1) by (2N+1) normal lines around every surviving
center. Both heights are simultaneous and independent of axial index. -/
theorem local_slab (f : Fold w) (R T N : ℕ) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (room : 3*N+4 ≤ R) :
    ∃ E : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (prefixSeeds w 512).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      ∀ i : Idx w, Center i → i ∉ E →
        ∃ d v p q l u, f.Region R T d (f.pos i) ∧ f.Slab (f.pos i) d v p q N l u := by
  refine ⟨f.stripDiscard R T,f.stripDiscard_bound R T,?_⟩
  · intro i a m
    exact center_slab a lo le room (fun h => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end FccHP.Fold
