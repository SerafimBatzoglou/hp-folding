module

public import HP3D.StripFlexEnds

/-! An enlarged or compressed row can settle any successor advertising the checked entrance. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

open Library.Dense

/-- The incoming row label may be used to begin the actual row a. Its
outgoing interface is at least as good as the one advertised by j. -/
def Move (i j : ℕ) (u : Flags) (x : Bool) (d : ℤ) :=
  ∃ (a v : ℕ) (f g : Flags),
    Enters i a ∧ Leaves j a ∧ u++[x]=f++g ∧ available a f v ∧ f.length≤27 ∧
    g ≠ [] ∧ g.length≤28 ∧ (x=true → g≠[false]) ∧
    (face a).meter+v+plainCost g ≤ 640 ∧
    prepaid i+(u.length:ℤ)+1+d ≤ (↑((face a).meter+v+plainCost g):ℤ)

variable {i j a b z v : ℕ} {u : Flags} {x : Bool} {d : ℤ}

theorem Move.paid (h : Move i j u x d) (s : Burst.Join j a x v) (g : Enters a b)
    (e : 27 ≤ z) :
    ∃ k w, Enters i k ∧ Stock 1024 z k b (u++[x]) w ∧
      prepaid i+(u.length:ℤ)+1+d+v ≤ w := by
  obtain ⟨k,p,f,l,o,t,q,r,m,n,y,c,bnd,fee⟩ := h
  obtain ⟨legal,ac⟩ := route t g s n c
  let h : Call := ⟨k,f,l,p,v+plainCost l,r,n⟩
  have h1 : h.word=u++[x] := q.symm
  have h2 : h.amount=(face k).meter+p+(v+plainCost l) := rfl
  have hv := s.2.2.2.1
  have ok : Ordinary 1024 z h b :=
    ⟨original o.1,original g.1,by omega,m,by change l.length≤z+1;omega,
      legal,Nat.add_le_add_right ac _⟩
  refine ⟨k,h.amount,o,h1 ▸ Stock.one ok,?_⟩
  omega

theorem ordinary (e : i<1490) (h : u.length=(entry i).count) (p : u.length≤27)
    (g : available i u 0) (l : (face i).meter≤640) (x : Bool) :
    Move i i u x 0 := by
  have t : plainCost [x]=0 := rfl
  refine ⟨i,0,u,[x],sameEntrance e,sameExit i,rfl,g,p,by simp,by simp,
    fun y => by simp [y],by omega,?_⟩
  unfold prepaid
  omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
