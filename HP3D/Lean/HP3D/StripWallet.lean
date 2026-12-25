module

public import HP3D.StripLocal

/-! Credit for arbitrary successor rows, backed by the actual crossing payment of one last row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train
open Detour.Library.Dense

def face (i : ℕ) := (entry i).panel

/-- A credit of 200 times any claimed crossing, with an explicit cap.
The Boolean indicates whether an increase in entrance coordinate is allowed. -/
def wallet (i : ℕ) (wide : Bool) : Credit := fun j r =>
  j < 1490 ∧ Bend.allowed (face i).y (face j).x ∧
  ((face i).y < (face j).x → wide=true) ∧
  ∃ n : ℕ, n ≤ 256 ∧ n ≤ (face i).across (face j) ∧ r=200*(n:ℤ)

theorem wallet_bound {i j : ℕ} {wide : Bool} {r : ℤ} (h : wallet i wide j r) :
    0 ≤ r ∧ r ≤ 51200 := by
  obtain ⟨_,_,_,n,_,_,rfl⟩ := h
  omega

theorem wallet_move {M Z i v : ℕ} {f t : Flags} {a : Credit} {r z : ℤ}
    {wide : Bool} (g : a i r) (h : i<1490) (u : available i f v)
    (m : (face i).meter + v + plainCost t + 256 ≤ M)
    (e : f.length ≤ 27) (k : t.length ≤ Z+1) (b : t≠[])
    (w : wide=true → t≠[false])
    (d : z ≤ r + 200*((face i).meter + v + plainCost t : ℕ)) :
    Fund M Z a (wallet i wide) (f++t) z := by
  intro j q p
  obtain ⟨l,y,x,n,L,N,rfl⟩ := p
  let c : Call := ⟨i,f,t,v,n+plainCost t,u,b⟩
  have eq : c.amount=(face i).meter+v+(n+plainCost t) := rfl
  have o : Ordinary M Z c j := by
    refine ⟨original h,original l,by omega,e,k,⟨y,b,fun s => w (x s)⟩,?_⟩
    exact Nat.add_le_add_right N _
  exact ⟨i,r,c.amount,g,.one o,by omega⟩

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
