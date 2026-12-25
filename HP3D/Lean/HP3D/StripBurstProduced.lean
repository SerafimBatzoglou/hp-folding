module

public import HP3D.StripBurstPlayed

/-! Every newly computed record has a genuine fork. Only inputs may rely on the stop alternative. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Run

variable {t : Bool → List Shape} {A : Offers} {f : ℕ → Sheet}
    {l m : List Node} {s : List ℕ}

def Genuine (t : Bool → List Shape) (A : Offers) (i : Node) :=
  Valid i.value ∧ Node.Played t A i

def Ready (t : Bool → List Shape) (A : Offers) (i : Node) :=
  Valid i.value ∧ Node.Usable t A i

theorem Genuine.ready {i : Node} (h : Genuine t A i) : Ready t A i := ⟨h.1,h.2.use⟩

theorem produced (a : Book t) (e : Verified t f)
    (p : ∀ i ∈ l, Ready t A i) (r : run f l s = some m) :
    ∃ q, m=q++l ∧ q.length=s.length ∧ ∀ i ∈ q, Genuine t A i := by
  induction s generalizing l with
  | nil =>
    cases r
    exact ⟨[],rfl,rfl,by simp⟩
  | cons u s ih =>
    rw [run] at r
    split at r
    · contradiction
    rename_i k g
    obtain ⟨v,i,o,j,h,y,z⟩ := once a e (fun i d => (p i d).1) g
    have f' : Genuine t A k := ⟨v,Node.fork (p i o).2 (p j h).2 y z⟩
    obtain ⟨q,w,b,c⟩ := ih (l:=k::l) (by
      intro d a'
      rcases List.mem_cons.mp a' with rfl|d'
      · exact f'.ready
      exact p d d') r
    refine ⟨q++[k],by simp [w],by simp [b],?_⟩
    intro d a'
    rcases List.mem_append.mp a' with u'|u'
    · exact c d u'
    rwa [List.mem_singleton.mp u']

theorem exported (a : Book t) (e : Verified t f)
    (p : ∀ i ∈ l, Ready t A i) (r : run f l s = some m) :
    ∀ i ∈ m.take s.length, Genuine t A i := by
  obtain ⟨q,w,b,c⟩ := produced a e p r
  rw [w,← b,List.take_left]
  exact c

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
