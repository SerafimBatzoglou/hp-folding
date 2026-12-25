module

public import HP3D.SkewRoute

/-! A complete chain of n occupied bands in a prefix of the half. The unused end will allow a terminal descent below the whole tilted slab. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads Sweep

variable {n B s w : ℕ} {f : Bool} {b : Gaps} {u : Fin n → Gaps}
  {m : Fin n → ℕ} {F : Fin n → List Bool} {a : Fin n → Fin s}

variable {P W : ℕ} {p δ : ℝ} {l r : Fin n → ℤ}

def Through (F : Fin n → List Bool) (f : Bool) (w B : ℕ) (a : Fin n → Fin s)
    (b : Gaps) :=
  ∃ (i j : Fin n) (x t y : Gaps) (k : ℕ) (p q : Tip),
    b=x++t++y ∧ i.val=0 ∧ 10 ≤ x.length ∧ 9 ≤ y.length ∧
    k+9 ≤ 6*(n*B)+23*n ∧ Pinned w f i (dir n f i) p ∧ Pinned w f j (!(dir n f j)) q ∧
    Chain t (rooms w f (univ : Finset (Fin n))) p q k (pool F w f a) (pool F w f a) 0

theorem traverse (g : Depth.Schedule u B 10 b)
    (h : ∀ i, Run w f i (u i) (m i) (base F w f a i) (pool F w f a))
    (d : 0 < n) (e : ∀ i, m i ≤ 6*B+14) :
    Through F f w B a b := by
  let i : Fin n := ⟨0,d⟩
  obtain ⟨x,t,y,j,k,r,v,o,_,c,L,R,q,z,a'⟩ := route h g (n-1) i (by unfold i; simp; omega)
  have b : Ici i=univ := by ext m; simp [i]; exact Nat.zero_le m.val
  rw [b] at a' c
  refine ⟨i,j,x,t,y,k,L,R,r,rfl,by omega,by omega,?_,q,z,a'⟩
  rw [c]
  refine (sum_le_sum (fun i _ => Nat.add_le_add_right (e i) 9)).trans ?_
  simp
  exact le_of_eq (by ring)

theorem stack (h : ∀ i, Row (F i) (u i) (l i) (r i)) (v : Ready B W w s p δ F)
    (e : Depth.Schedule (fun i => Parse.orient (dir n f i) (u i)) B P b)
    (g : Room n B P W w s) (sl : s+30 ≤ P) (d : 0 < n) (a : Fin n → Fin s) :
    Through F f w B a b := by
  obtain ⟨x,y,t,c⟩ := e.extend (k:=P-10) (by omega)
  rw [show P-(P-10)=10 by omega] at c
  apply traverse (m:=fun i => 7+6*(u i).length+7) c _ d
  · intro i
    obtain ⟨_,_,_,e,v⟩ := e.place i
    rw [(Parse.oriented ..).2.2,add_mul,one_mul] at v
    omega
  intro i
  have := t i
  exact (h i).launch g v.fit (v.wide i) sl (by omega) (by omega) a f

end HP3D.Profile.Runs.Skew
