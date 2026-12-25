module
public import TriAPX.SpineBuild

/-! The injective rack between the first and last slots, and exact
socket positions in the joint path. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i j : ℕ} {T : ℤ} (A : Outer k T)

def spine : Spine (8*k) where
  nonempty := by have := A.live; omega
  piece := A.rack.visit
  cut := A.cut
  ends _ a b := A.cut_ends a b
  pieces _ _ h g _ := A.rack.different_visits h g
  cuts _ _ a b u v _ := A.cuts_disjoint a b u v
  touch _ _ a b t _ := A.cut_visit a b t

def core := A.spine.all.path

theorem core_ends :
    A.core.start = (axis (10*T) 0,0) ∧ A.core.finish = (axis (10*T) (16*k-1),0) := by
  obtain ⟨e,g,_⟩ := openings A.live
  unfold core
  rw [A.spine.all.start,A.spine.all.finish]
  change (A.rack.visit 0 _).start = _ ∧ (A.rack.visit (8*k-1) _).finish = _
  rw [(A.rack.ends _).1,(A.rack.ends _).2,e,g]
  exact ⟨rfl,rfl⟩

theorem cover {z : Site} (p : A.core.visits z) :
    (∃ i, ∃ b : i < 8*k, (A.rack.visit i b).visits z) ∨
      (∃ i, ∃ a : 0 < i, ∃ b : i < 8*k, (A.cut i a b).visits z) := by
  rcases A.spine.all.cover z p with ⟨i,u,_,s⟩|⟨i,a,b,_,s⟩
  · exact .inl ⟨i,u,s⟩
  exact .inr ⟨i,a,b,s⟩

theorem clock_shift (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R)
    (h : i < 8*k) : A.spine.clock i h = B.spine.clock i h := by
  apply A.spine.same_time B.spine
  · intro j t
    change (A.rack.visit j t).len = (B.rack.visit j t).len
    rw [same]
  exact fun _ a b => A.cut_length B same radius a b

theorem core_length (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.core.len = B.core.len := by
  rw [core,core,A.spine.all.len,B.spine.all.len,A.clock_shift B same radius]
  change _ + (A.rack.visit _ _).len = _ + (B.rack.visit _ _).len
  rw [same]

def socket (i : ℕ) (t : i < 8*k) :=
  A.spine.clock i t + (A.rack.unit i t).margin (rear k i) false

theorem socket_shift (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R)
    (h : i < 8*k) : A.socket i h = B.socket i h := by
  rw [socket,socket,A.clock_shift B same radius,same]

theorem trace (h : i < 8*k) {x : ℤ} (l : 0 ≤ x) (u : x ≤ Strip.steps (A.rack.unit i h).j) :
    A.core.atTime (A.socket i h+x) =
      Strip.walk (A.rack.unit i h).j (rear k i) (Mount.small k (strip k i)) x +
        (A.rack.unit i h).shift := by
  rw [core,socket,add_assoc]
  have p := (A.rack.unit i h).margin_pos (rear k i) false
  refine (A.spine.all.trace i h (by omega) _ (by omega) ?_).trans
    ((A.rack.unit i h).trace _ l u)
  change _ ≤ ((A.rack.unit i h).draw (rear k i)).len
  rw [Mount.length]
  have := (A.rack.unit i h).margin_pos (rear k i) true
  omega

theorem socket_interval (h : i < 8*k) :
    A.spine.clock i h < A.socket i h ∧
    A.socket i h + Strip.steps (A.rack.unit i h).j < A.spine.clock i h + (A.spine.piece i h).len := by
  unfold socket
  change _ ∧ _ < _ + ((A.rack.unit i h).draw (rear k i)).len
  rw [Mount.length]
  have := (A.rack.unit i h).margin_pos (rear k i) false
  have := (A.rack.unit i h).margin_pos (rear k i) true
  omega

theorem apart (h : i < 8*k) (t : j < 8*k) (lt : i < j) :
    A.socket i h + Strip.steps (A.rack.unit i h).j < A.socket j t :=
  lt_trans (A.socket_interval h).2 (lt_of_le_of_lt (A.spine.order h t lt) (A.socket_interval t).1)

theorem socket_bounds (h : i < 8*k) :
    0 < A.socket i h ∧ A.socket i h + Strip.steps (A.rack.unit i h).j < A.core.len := by
  refine ⟨lt_of_le_of_lt (A.spine.nonneg h) (A.socket_interval h).1,?_⟩
  exact lt_of_lt_of_le (A.socket_interval h).2 (A.spine.all.room h (by omega) le_rfl)

end TriAPX.Slots.Outer
