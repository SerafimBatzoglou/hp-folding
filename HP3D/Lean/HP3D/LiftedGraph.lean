module

public import HP3D.ProjectionCommon

/-! Lift the compressed arcs by the bit recording the most recently completed nonempty zero run. Both values are present before trimming. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

abbrev Lift := Arc × Bool
abbrev State := Vertex × Bool

def follow (a : Lift) := if feature 3 a.1 then !(feature 7 a.1) else a.2
def lift (e : History.Edge) : Lift := (image e,e.val.2)

theorem follow_eq (e : History.Edge) : follow (lift e) = History.update e := by
  have s := common e
  change (if feature 3 (image e) then !(feature 7 (image e)) else e.val.2) = _
  rw [s.start,s.single,History.singleton,History.update]
  split <;> simp_all only [Bool.and_true]

def graph : Walk Lift State where
  tail a := (tail a.1,a.2)
  head a := (head a.1,follow a)
  read a i := lift (History.window a i)
  next a i := by
    apply Prod.ext
    · exact next_image a i
    exact (History.update_at a i).symm.trans (follow_eq _).symm

def charge (j : ℕ) (a : Lift) :=
  if j = 8 then a.2 && feature 7 a.1 else feature j a.1

theorem streak (e : History.Edge) : charge 8 (lift e) = History.streak e := by
  change (e.val.2 && feature 7 (image e)) = _
  rw [(common e).single]; rfl

def stats (p : Lift → ℝ) (j : ℕ) :=
  ∑ a, p a * if charge j a then 1 else 0

variable (L : Limit)

def z := stats (graph.flow L)

theorem law : Circulation graph (graph.flow L) := graph.law L

theorem integrate (j : ℕ) :
    z L j = History.freq L (fun e => charge j (lift e)) := by
  rw [← History.represents]
  exact (graph.event L (charge j)).symm

theorem count_column (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) :
    counts L b k = z L (Poly.column b k) := by
  rw [projects_rate L b h,integrate]
  have neq : Poly.column b k ≠ 8 := by
    unfold Poly.column
    dsimp
    split <;> omega
  simp only [charge,neq,ite_false,lift]

theorem base :
    z L 0 = 1 ∧ z L 1 = L.rate missed ∧ z L 2 = L.rate positive ∧
    z L 3 = L.rate start ∧ z L 4 = L.rate matched ∧
    z L 7 = History.freq L History.singleton ∧ z L 8 = History.freq L History.streak := by
  obtain ⟨g,r,_,v,_,m⟩ := History.common L
  have h (j : ℕ) (q : j ≠ 8) : z L j = History.freq L (fun e => feature j (image e)) := by
    rw [integrate]; simp only [charge,q,ite_false,lift]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 7 (by decide),integrate L 8,g,r,v,m]
  have a : History.freq L (fun e => feature 0 (image e)) = 1 := by
    simp only [History.freq,(common _).mass,ite_true,mul_one,(History.law L).mass]
  simp only [a,(common _).positive,(common _).miss,(common _).start,(common _).matchF,
    (common _).single,streak,and_self]

theorem sheet :
    28 + 8*z L 2 + Poly.evaluate (z L) ≤ 8*L.Q := by
  rw [(base L).2.2.1]
  exact Poly.projected L _ (fun b _ h => count_column L b h)

end Quotient

end Batch
end Local
end
end HP3D.Profile
