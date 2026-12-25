module
public import TriAPX.Stubs

/-! Translate the slot line to height −2K and preserve the visit clocks. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i : ℕ} {T l r : ℤ} (A : Outer k T) (p : 0 ≤ l) (q : 0 ≤ r)
local notation "J" => spanBudget k T
local notation "X" => axis (10*T) 0
local notation "Y" => axis (10*T) (16*k-1)

def base : Site := (0,-2*A.S.K)
def draw := (A.unitPath p q).shift A.base

theorem ports :
    (A.draw p q).start = (-(25*J),l-2*A.S.K) ∧
    (A.draw p q).finish = (25*J,r-2*A.S.K) := by
  change (A.unitPath p q).start+A.base = _ ∧ (A.unitPath p q).finish+A.base = _
  rw [unitPath,Route.append_start,Route.append_finish,entered,Route.append_start,
    (A.incoming p).ends.1,(A.outgoing q).ends.2]
  simp [base,incoming,outgoing]
  omega

theorem lead_length :
    (A.incoming p).path.len = l+27*J+X ∧ (A.outgoing q).path.len = 27*J-Y+r := by
  simp only [incoming,outgoing,Lead.path]
  omega

theorem draw_length :
    (A.draw p q).len = (l+27*J+X)+A.core.len+(27*J-Y+r) := by
  change (A.incoming p).path.len + A.core.len + (A.outgoing q).path.len = _
  rw [(A.lead_length p q).1,(A.lead_length p q).2]

theorem same_length (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    (A.draw p q).len = (B.draw p q).len := by
  rw [A.draw_length,B.draw_length,A.core_length B same radius]

def offset (i : ℕ) (t : i < 8*k) := (A.incoming p).path.len + A.socket i t

theorem same_offset (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R)
    (h : i < 8*k) : A.offset p i h = B.offset p i h := by
  rw [offset,offset,A.socket_shift B same radius,(A.lead_length p p).1,(B.lead_length p p).1]

theorem draw_bounds (h : i < 8*k) :
    0 < A.offset p i h ∧
      A.offset p i h + Strip.steps (A.rack.unit i h).j < (A.draw p q).len := by
  have := (A.incoming p).path.nonneg
  have := (A.outgoing q).path.nonneg
  have := A.socket_bounds h
  unfold offset
  change _ ∧ _ < (A.incoming p).path.len + A.core.len + (A.outgoing q).path.len
  omega

theorem draw_trace (h : i < 8*k) {x : ℤ} (l₀ : 0 ≤ x) (u : x ≤ Strip.steps (A.rack.unit i h).j) :
    (A.draw p q).atTime (A.offset p i h+x) =
      Strip.walk (A.rack.unit i h).j (rear k i) (Mount.small k (strip k i)) x +
        (A.rack.unit i h).shift + A.base := by
  change (A.unitPath p q).atTime _ + A.base = _
  have t := A.socket_bounds h
  rw [unitPath,offset,add_assoc,Route.earlier]
  · rw [entered,Route.later _ _ _ (by omega),A.trace h l₀ u]
  change _ ≤ (A.incoming p).path.len + A.core.len
  omega

end TriAPX.Slots.Outer
