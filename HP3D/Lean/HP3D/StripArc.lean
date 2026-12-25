module

public import HP3D.StripLanes

/-! Reusable row arcs. A direct step, a single internal residue and a long route may be offered independently. Alternative interiors can share sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def bit (i : ℕ) := 1 <<< i

theorem bit_self (i : ℕ) : point i ∈ zone (bit i) := by
  simp [atPoint,bit,Nat.shiftLeft_eq]

theorem inj : Function.Injective point := Function.LeftInverse.injective index

structure Arc where
  x : ℕ
  y : ℕ
  direct : Bool
  q : ℕ
  a : ℕ
  b : ℕ
  m : ℕ

namespace Arc

def mask (c : Arc) := (if c.q = 0 then 0 else bit c.q) ||| c.m
def piece (c : Arc) := bit c.x ||| c.mask
def area (c : Arc) := insert (point c.y) (zone c.piece)

def track (c : Arc) (id : ℕ) : Bool :=
  match lanes[id]? with
  | some t => t.M == c.m && t.i == c.a && t.j == c.b
  | none => false

def test (c : Arc) (id : ℕ) : Bool :=
  c.x != c.y && !c.mask.testBit c.x && !c.mask.testBit c.y &&
  (!c.direct || adjacent (point c.x) (point c.y)) &&
  (c.q == 0 || (adjacent (point c.x) (point c.q) && adjacent (point c.q) (point c.y))) &&
  (c.m == 0 || (adjacent (point c.x) (point c.a) &&
    adjacent (point c.b) (point c.y) && c.track id))

structure Sound (c : Arc) : Prop where
  short : c.direct → Step (point c.x) (point c.y)
  one : c.q ≠ 0 → Span c.area (point c.x) (point c.y) (point c.q) (point c.q) 0 123
  many : c.m ≠ 0 → ∀ n, 0 < n → Span c.area (point c.x) (point c.y)
    (point c.a) (point c.b) n 123

variable {c : Arc} {id : ℕ}

theorem tracked (e : c.track id = true) :
    Travel (zone c.m) (point c.a) (point c.b) 123 := by
  unfold track at e
  split at e
  next t h =>
    have v := lanes_valid (List.mem_of_getElem? h)
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [e.1.1,e.1.2,e.2] at v
    exact v
  contradiction

theorem ends (c : Arc) : point c.x ∈ c.area ∧ point c.y ∈ c.area :=
  ⟨.inr (includeL _ _ (bit_self c.x)),.inl rfl⟩

theorem middle (c : Arc) : zone c.mask ⊆ c.area := by
  rw [area,piece,joined]
  exact fun _ h => .inr (.inr h)

theorem sound (e : c.test id = true) : c.Sound := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    bne_iff_ne,beq_iff_eq,adj_iff] at e
  obtain ⟨⟨⟨⟨⟨d,i⟩,j⟩,a⟩,b⟩,g⟩ := e
  have diff := inj.ne d
  refine ⟨fun u => a.resolve_left (by simp [u]),?_,?_⟩
  · intro h
    obtain ⟨p,r⟩ := b.resolve_left h
    apply Span.single p r diff c.ends.1 c.ends.2
    apply middle
    rw [mask,ite_eq_right h]
    exact includeL _ _ (bit_self _)
  intro h n hn
  obtain ⟨⟨p,r⟩,t⟩ := g.resolve_left h
  refine ⟨p,r,diff,c.ends.1,c.ends.2,(tracked t n hn).mono ?_ le_rfl⟩
  intro v hv
  have k : v ∈ zone c.mask := by rw [mask,joined]; exact .inr hv
  refine ⟨middle c k,?_,?_⟩
  · rintro rfl
    simp [atPoint,i] at k
  rintro rfl
  simp [atPoint,j] at k

end Arc
end Detour

end HP3D.Profile.Runs.Strip
