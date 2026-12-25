module

public import HP3D.Coordinates

/-! Compare lattice sites, check adjacency and test both validity predicates. -/
@[expose] public section
namespace HP3D.Cost
open FccHP CubicHP.Machine.Stack

variable {U V : Type} {x : U → Bits} {w : V → Bits} {a b : U → Site}
  {p : U → Path} {s : U → Word}

theorem Location.via (h : Location x a) (g : V → U) (r : Writes w (fun v => x (g v))) :
    Location w (fun v => a (g v)) :=
  ⟨h.first.via g r,h.second.via g r,h.third.via g r⟩

theorem Location.const (x : U → Bits) (d : Site) : Location x (fun _ => d) :=
  ⟨Signed.const x _,Signed.const x _,Signed.const x _⟩

theorem Location.sub (h : Location x a) (k : Location x b) :
    Location x (fun u => a u - b u) :=
  ⟨h.first.sub k.first,h.second.sub k.second,h.third.sub k.third⟩

theorem Location.eq (h : Location x a) (k : Location x b) : Test x (fun u => a u = b u) :=
  ((h.first.eq k.first).and ((h.second.eq k.second).and (h.third.eq k.third))).iff
    fun _ => by simp [Prod.ext_iff]

theorem Location.mem (h : Location x a) (D : Finset Site) : Test x (fun u => a u ∈ D) := by
  induction D using Finset.induction_on with
  | empty => exact (Test.const x False).iff fun _ => by simp
  | @insert d D _ ih => exact ((h.eq (.const _ d)).or ih).iff fun _ => Finset.mem_insert.symm

theorem Location.adj (h : Location x a) (k : Location x b) : Test x (fun u => Adj (a u) (b u)) :=
  (k.sub h).mem dirs

theorem Location.ht (h : Location x a) : Signed x (fun u => height (a u)) :=
  (h.second.add h.third).sub h.first

theorem Motion.simple (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs) :
    Test x (fun u => ∀ i < (p u).length, ∀ j < (p u).length,
      HP3D.point (p u) i = HP3D.point (p u) j → i = j) := by
  apply h.len.all
  intro V g y i src ix
  have a := (h.via g src).point (fun v => ok (g v)) ix
  apply (h.len.via g src).all
  intro W f z j sy jx
  have b := ((h.via g src).via f sy).point (fun v => ok (g (f v))) jx
  exact ((a.via f sy).eq b).imp ((ix.via f sy).eq jx)

theorem Motion.slab (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs) :
    Test x (fun u => ∀ i < (p u).length, 0 < height (HP3D.point (p u) i) ∧
      height (HP3D.point (p u) i) ≤ height (p u).sum) := by
  apply h.len.all
  intro V g y i src ix
  have a := ((h.via g src).point (fun v => ok (g v)) ix).ht
  have b := ((h.total ok).ht.via g src)
  exact ((a.le (.const y 0)).neg.iff fun _ => not_le).and (a.le b)

def Input (x : U → Bits) (s : U → Word) := Writes x (fun u => letters (s u))

theorem Input.via (h : Input x s) (g : V → U) (r : Writes w (fun v => x (g v))) :
    Input w (fun v => s (g v)) := Writes.via h g r

theorem Input.len (h : Input x s) : Num x (fun u => (s u).length) :=
  (Writes.len h).congr fun _ => letters_length _

theorem Motion.passes (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (word : Input x s) (slab : Bool) : Test x (fun u => Search.passes slab (s u) (p u)) :=
  (h.len.eq word.len).and ((h.simple ok).and ((Test.const x (slab = true)).imp (h.slab ok)))

end HP3D.Cost
