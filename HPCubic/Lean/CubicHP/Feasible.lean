module

public import CubicHP.Coordinates

/-! Compare lattice sites, check adjacency and test length and simplicity. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack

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

theorem Motion.simple (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs) :
    Test x (fun u => ∀ i < (p u).length, ∀ j < (p u).length,
      CubicHP.Ratio.point (p u) i = CubicHP.Ratio.point (p u) j → i = j) := by
  apply h.len.all
  intro V g y i src ix
  have a := (h.via g src).point (fun v => ok (g v)) ix
  apply (h.len.via g src).all
  intro W f z j sy jx
  have b := ((h.via g src).via f sy).point (fun v => ok (g (f v))) jx
  exact ((a.via f sy).eq b).imp ((ix.via f sy).eq jx)

def Input (x : U → Bits) (s : U → Word) := Writes x (fun u => letters (s u))

theorem Input.via (h : Input x s) (g : V → U) (r : Writes w (fun v => x (g v))) :
    Input w (fun v => s (g v)) := Writes.via h g r

theorem Input.len (h : Input x s) : Num x (fun u => (s u).length) :=
  (Writes.len h).congr fun _ => letters_length _

theorem Motion.passes (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (word : Input x s) : Test x (fun u => Search.passes (s u) (p u)) :=
  (h.len.eq word.len).and (h.simple ok)

end CubicHP.Ratio.Cost
