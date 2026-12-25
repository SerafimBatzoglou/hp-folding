module

public import HP3D.ListedPolynomial

/-! Enumerate the isolated-pair and even-run terms in the signed polynomial. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

set_option maxHeartbeats 800000

namespace Pair
open Poly

def items : List Code := [
  (false,false,1),(false,false,2),(false,true,0),(false,true,1),
  (false,true,2),(true,false,0),(true,false,2),(true,true,0),
  (true,true,2)]

def guard (c : Code) : Option ℕ :=
  if c.2.2 = 1 then some 1 else if c.2.2 = 2 then some 62 else none
def terms (c : Code) (i : Bool) := Poly.bonus i (src c) (dst c) (guard c)

theorem rates (c : Code) (L : Limit) (i : Bool) :
    freq L.rate i (Isolated.source c) = counts L i (src c) ∧
    freq L.rate (!i) (Isolated.host c) = counts L (!i) (dst c) := by
  constructor
  · apply identifies
    · rw [← src_eq c]
      obtain ⟨l,b,j⟩ := c; cases l <;> cases b <;> fin_cases j
      all_goals rfl
    obtain ⟨l,b,j⟩ := c; cases l <;> cases b <;> fin_cases j
    all_goals simp [src]
  apply identifies
  · rw [← host_eq c]
    obtain ⟨l,b,j⟩ := c; cases l <;> cases b <;> fin_cases j
    all_goals rfl
  obtain ⟨l,b,j⟩ := c; cases l <;> cases b <;> fin_cases j
  all_goals simp [dst]

theorem priced (L : Limit) :
    Poly.value (counts L) (pack items terms) =
      Poly.total (fun i => 5 * Isolated.totalRate L.rate i) := by
  apply pack_eq _ _ _ Isolated.codes 5 (fun c i => Isolated.rate c L.rate i) (by decide +kernel)
    (by decide +kernel)
  intro c _ i
  obtain ⟨a,b⟩ := rates c L i
  simp only [terms,bonus_eq,Poly.extra,guard,Isolated.rate,tripleCost,pairCost,a,b,m1,m62]
  split_ifs <;> simp

end Pair

namespace Even
open Poly
open EvenRun (Code)

def items : List Code := [
  (false,.bypassed,false),(false,.bypassed,true),(false,.lifted,false),(false,.lifted,true),
  (true,.safe,true),(true,.head,false),(true,.head,true),(true,.free,false),
  (true,.free,true),(true,.bypassed,false),(true,.bypassed,true),(true,.lifted,false),
  (true,.lifted,true)]

def guard (c : Code) : Option ℕ :=
  if c.2.1 = .head then some 1 else if c.2.1 = .lifted then some 9 else none
def terms (c : Code) (i : Bool) := Poly.bonus i (src c) (dst c) (guard c)

theorem rates (c : Code) (L : Limit) (i : Bool) :
    freq L.rate i (EvenRun.source c) = counts L i (src c) ∧
    freq L.rate (!i) (EvenRun.dest c) = counts L (!i) (dst c) := by
  constructor
  · apply identifies
    · rw [← source_eq c]
      obtain ⟨l,k,b⟩ := c; cases l <;> cases k <;> cases b
      all_goals rfl
    obtain ⟨l,k,b⟩ := c; cases l <;> cases k <;> cases b
    all_goals simp [src,cat]
  apply identifies
  · rw [← dest_eq c]
    obtain ⟨l,k,b⟩ := c; cases l <;> cases k <;> cases b
    all_goals rfl
  obtain ⟨l,k,b⟩ := c; cases l <;> cases k <;> cases b
  all_goals simp [dst,num]

theorem priced (L : Limit) :
    Poly.value (counts L) (pack items terms) =
      Poly.total (fun i => 5 * EvenRun.totalRate L.rate i) := by
  apply pack_eq _ _ _ EvenRun.codes 5 (fun c i => EvenRun.rate c L.rate i) (by decide +kernel)
    (by decide +kernel)
  intro c _ i
  obtain ⟨a,b⟩ := rates c L i
  simp only [terms,bonus_eq,Poly.extra,guard,EvenRun.rate,tripleCost,pairCost,a,b,m1,m9]
  split_ifs <;> simp

end Even

end Mask
end Local
end
end HP3D.Profile
