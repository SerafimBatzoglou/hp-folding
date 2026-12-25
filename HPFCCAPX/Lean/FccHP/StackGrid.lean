module

public import FccHP.StripeLoss

/-! Arbitrary widths of at least three. The middle height
absorbs the slab shift at every second marker. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {i j u v u' v' x y z : ℤ}

structure Grid where
  atX : ℤ → ℤ
  gap : ∀ i, atX i + 3 ≤ atX (i+1)

def height (i u : ℤ) := 5*(u+i/2)-i-1

namespace Grid
variable (G : Grid)

def visit (i u v : ℤ) : Visit :=
  ⟨G.atX (i-1),G.atX i,G.atX (i+1),height i u,v⟩

theorem before (i : ℤ) : G.atX (i-1)+3 ≤ G.atX i := by simpa using G.gap (i-1)

theorem increasing : StrictMono G.atX := by
  exact strictMono_int_of_lt_succ (fun k => by have := G.gap k; omega)

theorem coords (m : cart (x,y,z) ∈ (G.visit i u v).sites) :
    G.atX (i-1) ≤ x ∧ x ≤ G.atX (i+1) ∧ z = v ∧
    (y = height i u ∨ (x < G.atX i ∧ y = height i u-1) ∨
      (G.atX i < x ∧ y = height i u+1)) := by
  simp only [Visit.sites,Visit.black,Visit.marked,visit,stripe,pairs,
    Finset.mem_union,Finset.mem_image,Finset.mem_erase,Finset.mem_Icc,outer,
    cart_inj.eq_iff,Prod.mk.injEq] at m
  rcases m with ⟨t,_,_,_,_⟩|⟨⟨t,_,_,_,_⟩|⟨t,h,eq⟩⟩
  · omega
  · omega
  · split at eq <;> omega

theorem represented {p : Site} (m : p ∈ (G.visit i u v).sites) :
    ∃ x y z, p = cart (x,y,z) := by
  rcases Finset.mem_union.mp m with b|a
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp b
    exact ⟨_,_,_,rfl⟩
  rcases Finset.mem_union.mp a with a|a <;>
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a <;> exact ⟨_,_,_,rfl⟩

theorem key_eq {p : Site} (a : p ∈ (G.visit i u v).sites)
    (b : p ∈ (G.visit j u' v').sites) :
    i = j ∧ u = u' ∧ v = v' := by
  obtain ⟨x,y,z,rfl⟩ := G.represented a
  obtain ⟨li,ri,c,yi⟩ := G.coords a
  obtain ⟨lj,rj,d,yj⟩ := G.coords b
  have l := G.increasing.le_iff_le.mp (li.trans rj)
  have r := G.increasing.le_iff_le.mp (lj.trans ri)
  have hi : i < j → G.atX i ≤ x ∧ x ≤ G.atX j :=
    fun h => ⟨(G.increasing.monotone (show i ≤ j-1 by omega)).trans lj,
      ri.trans (G.increasing.monotone (show i+1 ≤ j by omega))⟩
  have hj : j < i → G.atX j ≤ x ∧ x ≤ G.atX i :=
    fun h => ⟨(G.increasing.monotone (show j ≤ i-1 by omega)).trans li,
      rj.trans (G.increasing.monotone (show j+1 ≤ i by omega))⟩
  unfold height at yi yj
  omega

end Grid
end FccHP.Stack
