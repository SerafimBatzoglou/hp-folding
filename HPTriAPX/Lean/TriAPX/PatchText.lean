module
public import TriAPX.PatchSchedule

/-! One mutually separated list of the six patch visits. At least one
polar site remains on either end of each row, even after reversal. -/
@[expose] public section
namespace TriAPX.Patch.Schedule
variable {k : ℕ} (M : Schedule k)

def atRow (d : Fin 3) (v : Bool) (i : Fin k) :=
  M.start d v + ((text d k).facing v).pos i

theorem range (d : Fin 3) (v : Bool) (i : Fin k) :
    M.start d v < M.atRow d v i ∧
      M.atRow d v i+4*(text d k).tag i+6 < M.finish d v := by
  have := margin d v i
  unfold atRow finish
  omega

theorem spacing (d c : Fin 3) (v t : Bool) (i j : Fin k) (ne : d ≠ c ∨ v ≠ t ∨ i ≠ j) :
    M.atRow d v i+4*(text d k).tag i+9 ≤ M.atRow c t j ∨
    M.atRow c t j+4*(text c k).tag j+9 ≤ M.atRow d v i := by
  by_cases h : d = c ∧ v = t
  · obtain ⟨rfl,rfl⟩ := h
    have e := ((text d k).facing v).apart i j (by simpa using ne)
    rw [Triples.facing_tag,Triples.facing_tag] at e
    unfold atRow
    omega
  have := M.separate d c v t (by tauto)
  have := M.range d v i
  have := M.range c t j
  omega

def table : Triples (Id k × Bool) where
  s := M.s
  pos z := M.atRow z.1.1 (side z.1.1 z.2) z.1.2
  tag z := (text z.1.1 k).tag z.1.2
  positive z := (text z.1.1 k).positive z.1.2
  stop z := (M.range _ _ _).2.le.trans (M.room _ _)
  apart := by
    rintro ⟨⟨d,i⟩,u⟩ ⟨⟨c,j⟩,v⟩ ne
    apply M.spacing d c (side d u) (side c v) i j
    by_contra! h
    obtain ⟨rfl,e,rfl⟩ := h
    have : u = v := by simpa only [twice] using congrArg (side d) e
    exact ne (by rw [this])

theorem paired : M.table.Paired := fun _ => rfl

theorem palette (z : Id k × Bool) : 64 < M.table.tag z ∧ M.table.tag z ≤ 88 :=
  limits z.1.1 z.1.2

def insert (d : Fin 3) (v : Bool) : (text d k).Insert M.table where
  start := M.start d v
  rev := v
  key i := ((d,i),side d v)
  room := M.room d v
  tag _ := rfl
  place i := by
    change (M.atRow d (side d (side d v)) i : ℤ) = _
    rw [twice,atRow,Nat.cast_add]
    have := (text d k).stop i
    cases v
    · rfl
    change _ + ((((text d k).s - ((text d k).pos i+4*(text d k).tag i+6) : ℕ)) : ℤ) =
      _ + ((text d k).s - (((text d k).pos i : ℤ)+4*(text d k).tag i+6))
    omega

end TriAPX.Patch.Schedule
