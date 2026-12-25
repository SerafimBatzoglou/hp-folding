module

public import HP3D.StripBurstNode

/-! A postorder instruction stream with two backwards references and a variable number of deposits. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

namespace Run

def frame (c : ℕ) : Frame :=
  ⟨c.testBit 3,c.testBit 2,c.testBit 1,c.testBit 0,⟨(c >>> 4)%32,(c >>> 9)%8388608⟩⟩

def left (u : ℕ) := u%65536
def right (u : ℕ) := (u >>> 16)%65536
def header (u : ℕ) := frame (u >>> 32)
def count (u : ℕ) := (u >>> 64)%512
def body (u : ℕ) := u >>> 73

def step (f : ℕ → Sheet) (l : List Node) (u : ℕ) : Option Node :=
  match l[left u]?, l[right u]? with
  | some i,some j => Node.build f (header u) (count u) (body u) i j
  | _,_ => none

def run (f : ℕ → Sheet) : List Node → List ℕ → Option (List Node)
  | l,[] => some l
  | l,u::s =>
    match step f l u with
    | none => none
    | some r => run f (r::l) s

def initial (w : List (ℕ × ℕ)) : List Node := w.map fun x => ⟨frame x.1,x.2⟩

def test (f : ℕ → Sheet) (w : List (ℕ × ℕ)) (s : List ℕ) :=
  let l := initial w
  l.all (fun i => check 20 8400 i.value) && (run f l s).isSome

variable {t : Bool → List Shape} {f : ℕ → Sheet} {l m : List Node} {u : ℕ}
    {s : List ℕ} {k : Node}

def Invariant (t : Bool → List Shape) (P : Node → Prop) :=
  ∀ i j k, P i → P j → Valid k.value → Node.edge t k false i → Node.edge t k true j → P k

theorem once (a : Book t) (e : Verified t f) (p : ∀ i ∈ l, Valid i.value)
    (h : step f l u = some k) :
    Valid k.value ∧ ∃ i ∈ l, ∃ j ∈ l, Node.edge t k false i ∧ Node.edge t k true j := by
  unfold step at h
  split at h
  · rename_i i j o r
    have d := List.mem_of_getElem? o
    have q := List.mem_of_getElem? r
    have b := Node.sound a e (p i d) (p j q) h
    exact ⟨b.1,i,d,j,q,b.2⟩
  contradiction

theorem preserve {P : Node → Prop} (a : Book t) (e : Verified t f) (b : Invariant t P)
    (p : ∀ i ∈ l, Valid i.value ∧ P i) (h : run f l s = some m) :
    ∀ i ∈ m, Valid i.value ∧ P i := by
  induction s generalizing l with
  | nil =>
    cases h
    exact p
  | cons u s ih =>
    rw [run] at h
    split at h
    · contradiction
    rename_i k g
    obtain ⟨v,i,o,j,r,y,z⟩ := once a e (fun i d => (p i d).1) g
    refine ih ?_ h
    intro q d
    rcases List.mem_cons.mp d with rfl|d
    · exact ⟨v,b _ _ _ (p i o).2 (p j r).2 v y z⟩
    exact p q d

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
