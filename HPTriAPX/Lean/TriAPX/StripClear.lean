module
public import TriAPX.CellStrip

/-! On a grid gap all rows return to their base heights. At a common
abscissa compare either baseline heights or the two cell crossings. -/
@[expose] public section
theorem TriAPX.Patch.Grid.inside (G : TriAPX.Patch.Grid) {i n : ℕ} {Z : ℤ}
    (last : ((n : ℤ)+1)*G.s = Z) (lt : i < n) {t : ℤ}
    (lo : 0 ≤ t) (hi : t ≤ (G.cell i).path.len) :
    0 ≤ G.left i+G.elapsed i+t ∧ G.left i+G.elapsed i+t ≤ (G.total n Z last).path.len := by
  have b := (G.locate lt lo hi).1
  have h := (G.run i).path.nonneg
  rw [G.length] at h
  have := G.space i
  have := (G.endPath n Z last).path.nonneg
  rw [total,TriAPX.Patch.Across.joinLen]
  omega

namespace TriAPX.Patch.Single
open Dimensions Formula
variable (A : Single) (a : Assignment A.v) {r s : A.P.Lane} {z v : Site}

theorem stripSupply (m : (A.strip a r).path.visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  rcases A.stripSites a r m with ⟨e,_⟩|⟨_,_,_,u⟩
  · have h := (A.P.rowHeights (r.valid.2.trans (Nat.le_succ _))).1
    have := A.P.layerFit
    exact A.clearLow a i (by omega)
  exact A.crossSupply a u i

theorem stripAbove (lt : r.i < s.i) (x : z.1 = v.1)
    (m : (A.strip a r).path.visits z) (n : (A.strip a s).path.visits v) :
    v.2 < z.2 := by
  have h : A.P.height s.i < A.P.height r.i := by
    have := (A.P.stacked lt).1
    have := A.P.layerFit
    omega
  rcases A.stripSites a s n with ⟨e,_⟩|⟨k,l,u,p⟩
  · rw [e]
    rcases A.stripSites a r m with ⟨g,_⟩|⟨_,_,_,q⟩
    · exact h.trans_eq g.symm
    exact h.trans_le (A.crossSites a q).2.1
  have w := A.crossSites a p
  rcases A.stripSites a r m with ⟨g,f⟩|⟨j,_,_,q⟩
  · have b := f k l u
    rw [x] at b
    have e : |v.1-k*A.P.step| = Cell.half A.P := le_antisymm
      ((A.plug a s k).zone p).1 b
    rw [w.2.2 e,g]
    exact h
  have y := (A.crossSites a q).1
  rw [x] at y
  have e := A.P.singleCell y w.1
  subst k
  exact A.crossAbove a lt x q p

private theorem stamp {X Y : Route} {p : Site} {t s : ℤ} (e : X = Y) (w : t = s)
    (h : 0 ≤ s ∧ s ≤ Y.len) (q : Y.atTime s = p) :
    0 ≤ t ∧ t ≤ X.len ∧ X.atTime t = p := by
  rw [e,w]
  exact ⟨h.1,h.2,q⟩

theorem stripTest {j : ℤ} {u : Request A.n} (h : A.here a r j u) {t : ℤ}
    (l : 0 ≤ t) (v : t ≤ (A.C.text (A.testDisk u)).s) :
    let x := j*A.P.step-A.P.port+(2*j-1)*A.P.lift r.i+A.fees a r (j-1).toNat+t
    0 ≤ x ∧ x ≤ (A.strip a r).path.len ∧
    (A.strip a r).path.atTime x = (A.testRun a u).atTime t := by
  have b := A.valid a u
  rw [h.2] at b
  let i := (j-1).toNat
  have e : (i : ℤ)+1 = j := by unfold i; omega
  have lt : i < A.P.cells.toNat := by omega
  let d := Cell.half A.P-A.P.port+A.P.lift r.i+t
  have eq := A.crossAt a r j h l v
  have p : 0 ≤ d := by
    have := (A.window a r j).near
    have b₀ : 0 ≤ A.P.lift r.i := (A.window a r j).scale.2.2.1
    unfold d
    omega
  have q : d ≤ ((A.grid a r).cell i).path.len := by
    change d ≤ (A.cross a r ((i : ℤ)+1)).len
    rw [e,A.crossLength,A.charge a r j h]
    have := (A.window a r j).near
    have b₀ : 0 ≤ A.P.lift r.i := (A.window a r j).scale.2.2.1
    unfold d Lane.excess
    omega
  have y := (A.grid a r).totalAt (Z := A.P.Z) A.P.gridLength lt p q
  rw [A.elapsed] at y
  have c : ((A.grid a r).cell i).path = A.cross a r ((i : ℤ)+1) := rfl
  rw [c,e] at y
  have b₁ : (A.grid a r).left i = j*A.P.step-Cell.half A.P := by
    unfold Grid.left
    rw [e]
    rfl
  rw [b₁] at y
  have s : (A.strip a r).path = ((A.grid a r).total _ _ A.P.gridLength).path := rfl
  have o := (A.grid a r).inside (Z := A.P.Z) A.P.gridLength lt p q
  rw [A.elapsed,b₁] at o
  have time : j*A.P.step-A.P.port+(2*j-1)*A.P.lift r.i+A.fees a r i+t =
      j*A.P.step-Cell.half A.P+(2*(i : ℤ)*A.P.lift r.i+A.fees a r i)+d := by
    unfold d
    rw [show (i : ℤ) = j-1 by omega]
    ring
  exact stamp s time o (y.trans eq)

end TriAPX.Patch.Single
