module

public import HP3D.Stops

/-! Ordered triples of directions toward the other vertices of an
incident tetrahedron. An ordering specifies an oriented line in a
single active plane. The line step is q − p. -/
@[expose] public section
namespace HP3D.Upper
open FccHP

structure Trio where
  p : Site
  q : Site
  r : Site
  deriving DecidableEq

def orders (p q r : Site) : List Trio :=
  [⟨p,q,r⟩,⟨p,r,q⟩,⟨q,p,r⟩,⟨q,r,p⟩,⟨r,p,q⟩,⟨r,q,p⟩]

def signs : List ℤ := [1,-1]

def triples : List Trio :=
  signs.flatMap fun i => signs.flatMap fun j => signs.flatMap fun k =>
    orders (i,j,0) (i,0,k) (0,j,k)

def bearings := triples.toFinset

def crown (p : Site) : Finset Site := dirs.filter fun d => Touch p d

namespace Trio

def flip (t : Trio) : Trio := ⟨t.q,t.p,t.r⟩
def step (t : Trio) := t.q - t.p

structure Correct (t : Trio) : Prop where
  reverse : t.flip ∈ bearings
  distinct : crown t.p ≠ crown t.q
  past : t.p-t.q ∈ crown t.p
  future : t.q-t.p ∈ crown t.q
  railP : t.q-t.r ∈ dirs ∧ t.q-t.r ∉ crown t.p
  railQ : t.p-t.r ∈ dirs ∧ t.p-t.r ∉ crown t.q
  dir : t.step ∈ dirs
  other : t.step ∉ ({t.p,t.q,t.r} : Finset Site) ∧
    t.step ∉ crown t.p ∧ t.step ∉ crown t.r

set_option synthInstance.maxSize 512 in
instance (t : Trio) : Decidable (Correct t) := decidable_of_iff
    (t.flip ∈ bearings ∧ crown t.p ≠ crown t.q ∧ t.p-t.q ∈ crown t.p ∧
     t.q-t.p ∈ crown t.q ∧ (t.q-t.r ∈ dirs ∧ t.q-t.r ∉ crown t.p) ∧
     (t.p-t.r ∈ dirs ∧ t.p-t.r ∉ crown t.q) ∧ t.step ∈ dirs ∧
     t.step ∉ ({t.p,t.q,t.r} : Finset Site) ∧ t.step ∉ crown t.p ∧ t.step ∉ crown t.r)
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
     fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

set_option maxHeartbeats 4000000 in
theorem correct : ∀ t ∈ bearings, Correct t := by decide +kernel

def keeps (t : Trio) (o : Finset Site) :=
  o = {t.p,t.q,t.r} ∨ o = crown t.p ∨ o = crown t.q ∨ o = crown t.r

instance (t : Trio) (o : Finset Site) : Decidable (t.keeps o) := by unfold keeps; infer_instance

theorem keeps_flip (t : Trio) (o : Finset Site) : t.flip.keeps o ↔ t.keeps o := by
  simp only [keeps,flip,Finset.insert_comm t.q t.p]
  tauto

/-- For the neighboring black site one step d before this one,
the opposite set there is compatible if the shared colors agree. -/
def incoming (o : Finset Site) (d : Site) (before : Finset Site) :=
  -d ∉ o ∧ d ∉ before ∧ ∀ u ∈ dirs, d+u ∈ dirs → (u ∈ o ↔ d+u ∈ before)

instance (o : Finset Site) (d : Site) (before : Finset Site) :
    Decidable (incoming o d before) := by unfold incoming; infer_instance

def endAt (t : Trio) (o : Finset Site) :=
  ¬ t.keeps o ∧
    (incoming o t.step {t.p,t.q,t.r} ∨ incoming o t.step (crown t.p) ∨
     incoming o t.step (crown t.q) ∨ incoming o t.step (crown t.r))

def slot (t : Trio) (o : Finset Site) :=
  (o ≠ crown t.p ∧ incoming o (t.q-t.r) (crown t.p)) ∨
  (o ≠ crown t.q ∧ incoming o (t.p-t.r) (crown t.q))

instance (t : Trio) (o : Finset Site) : Decidable (t.endAt o) := by unfold endAt; infer_instance
instance (t : Trio) (o : Finset Site) : Decidable (t.slot o) := by unfold slot; infer_instance

end Trio
end HP3D.Upper
