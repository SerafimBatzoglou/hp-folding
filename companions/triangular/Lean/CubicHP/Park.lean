module

public import CubicHP.PatchDeficit

/-! A placed strand consists only of its H-to-H core. The conditions
    leave room for both tips to reach the exterior by straight rays. -/
@[expose] public section
namespace CubicHP.Build

structure Placed where
  source : Strand
  piece : Piece
  left : Rail
  right : Rail
  last : ℤ

def Bound (g : ℕ) (a : Rail) :=
  0 < a.1 ∧ a.1 ≤ 100*((g : ℤ)+1) ∧ 0 < a.2 ∧ a.2 ≤ 100*((g : ℤ)+1)

def Color (a : Rail) (white : Bool) := (a.1+a.2)%2 = (white.toNat : ℤ)

structure Placed.Legal (g m : ℕ) (S : Set Rail) (t : Placed) : Prop where
  trace : Trace t.piece (core t.source.gates) (0,t.left) (t.last,t.right)
  left_mem : t.left ∈ S
  right_mem : t.right ∈ S
  low : 0 ≤ t.last
  high : t.last ≤ 90*((m : ℤ)+1)
  even : t.last%2 = 0
  input : Color t.left t.source.white
  output : Color t.right t.source.white
  left_bound : Bound g t.left
  right_bound : Bound g t.right

def contents (ts : List Placed) := ts.flatMap Placed.piece

structure Parked (g m : ℕ) (S : Set Rail) (ts : List Placed) : Prop where
  legal : ∀ t ∈ ts, t.Legal g m S
  single : Single (contents ts)
  starts : (ts.map Placed.left).Nodup
  stops : (ts.map Placed.right).Nodup
  inside : ∀ c ∈ contents ts, c.2.2 ∈ S ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 94*((m : ℤ)+1)
  clear : ∀ t ∈ ts, ∀ c ∈ contents ts,
    (c.2.2 = t.left → 0 ≤ c.2.1) ∧ (c.2.2 = t.right → c.2.1 ≤ t.last)

variable {g m : ℕ} {S T : Set Rail} {p q : List Placed}

theorem contents_append (p q : List Placed) : contents (p ++ q) = contents p ++ contents q :=
  List.flatMap_append

theorem Parked.perm (h : Parked g m S p) (e : p.Perm q) : Parked g m S q := by
  have pe : (contents p).Perm (contents q) := List.Perm.flatMap_right _ e
  exact ⟨fun t ht => h.legal t (e.mem_iff.mpr ht),h.single.perm pe,
    (e.map Placed.left).nodup_iff.mp h.starts,(e.map Placed.right).nodup_iff.mp h.stops,
    fun c hc => h.inside c (pe.mem_iff.mpr hc),
    fun t ht c hc => h.clear t (e.mem_iff.mpr ht) c (pe.mem_iff.mpr hc)⟩

theorem Placed.Legal.mono {t : Placed} (h : t.Legal g m S) (sub : S ⊆ T) :
    t.Legal g m T :=
  { h with left_mem := sub h.left_mem, right_mem := sub h.right_mem }

theorem Parked.mono (h : Parked g m S p) (sub : S ⊆ T) : Parked g m T p where
  legal t m := (h.legal t m).mono sub
  single := h.single
  starts := h.starts
  stops := h.stops
  inside c m := ⟨sub (h.inside c m).1,(h.inside c m).2⟩
  clear := h.clear

end CubicHP.Build
