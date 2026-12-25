module

public import HP3D.StripFlexHeight

/-! A replay instruction takes two preceding records and checks the new bids for both continuation bits. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def frame (c : ℕ) : Lane.Frame :=
  ⟨c.testBit 3,c.testBit 2,c.testBit 1,c.testBit 0,⟨(c >>> 4)%32,(c >>> 9)%134217728⟩⟩

def once (q : Plan) (l : List Lane.Node) (u : ℕ) : Option Lane.Node :=
  match l[u%65536]?, l[(u >>> 16)%65536]? with
  | some i,some j => build q (frame (u >>> 32)) ((u >>> 68)%2048) (u >>> 79) i j
  | _,_ => none

def run (q : Plan) : List Lane.Node → List ℕ → Option (List Lane.Node)
  | l,[] => some l
  | l,u::s =>
    match once q l u with
    | none => none
    | some i => run q (i::l) s

variable {q : Plan} {A : Offers} {l m : List Lane.Node} {s : List ℕ} {i : Lane.Node} {u : ℕ}

theorem once_ok (p : ∀ k ∈ l, Ready q A k) (e : once q l u = some i) :
    Genuine q A i := by
  unfold once at e
  split at e
  · rename_i a b r f
    have g := p a (List.mem_of_getElem? r)
    have y := p b (List.mem_of_getElem? f)
    obtain ⟨z,t,w⟩ := build_ok g.1 y.1 e
    exact made g y z t w
  cases e

theorem produced (p : ∀ k ∈ l, Ready q A k) (e : run q l s = some m) :
    ∃ z, m=z++l ∧ z.length=s.length ∧ ∀ k ∈ z, Genuine q A k := by
  induction s generalizing l with
  | nil =>
    cases e
    exact ⟨[],rfl,rfl,by simp⟩
  | cons u s ih =>
    rw [run] at e
    split at e
    · cases e
    rename_i a g
    have r := once_ok p g
    obtain ⟨z,t,w,y⟩ := ih (l:=a::l) (by
      intro k m'
      rcases List.mem_cons.mp m' with rfl|e'
      · exact r.ready
      exact p k e') e
    refine ⟨z++[a],by simp [t],by simp [w],?_⟩
    intro k c
    rcases List.mem_append.mp c with o|o
    · exact y k o
    rwa [List.mem_singleton.mp o]

theorem exported (p : ∀ k ∈ l, Ready q A k) (e : run q l s = some m) :
    ∀ k ∈ m.take s.length, Genuine q A k := by
  obtain ⟨z,t,w,y⟩ := produced p e
  rw [t,← w,List.take_left]
  exact y

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
