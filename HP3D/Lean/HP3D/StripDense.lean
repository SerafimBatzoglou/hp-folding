module

public import HP3D.StripBill

/-! Numerical interface to the dense layers. Both orientations have the same extra mask, hence the same payments. They have reversed endpoints and accept an all-zero interior. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

def index (p : Bool) (j : ℕ) := 1490+(if p then 47 else 0)+j%47
def row (p : Bool) (j : ℕ) := (entry (index p j)).panel
def span (j : ℕ) := (entry (index false j)).count+1
def pay (j : ℕ) := (row false j).meter
def cross (i j : ℕ) := (row false i).across (row false j)

def test (p : Bool) (j : ℕ) :=
  let q := row p j
  let a := index p j
  (q.n == 1) && (q.x == if p then 3 else 0) && (q.y == if p then 0 else 3) &&
    (q.E == (row false j).E) && ((entry a).count == span j-1) &&
    (table a == [Solid.terms (span j-1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem tested : (List.range 47).all (fun j => test false j && test true j) = true := by
  decide +kernel

theorem check (p : Bool) (j : ℕ) : test p j = true := by
  have a := List.all_eq_true.mp tested (j%47) (List.mem_range.mpr (by omega))
  have h : test p (j%47) = true := by
    cases p
    · exact (Bool.and_eq_true_iff.mp a).1
    exact (Bool.and_eq_true_iff.mp a).2
  simpa only [test,row,span,index,Nat.mod_mod] using h

theorem facts (p : Bool) (j : ℕ) :
    (row p j).n=1 ∧ (row p j).x=(if p then 3 else 0) ∧
    (row p j).y=(if p then 0 else 3) ∧ (row p j).E=(row false j).E ∧
    (entry (index p j)).count=span j-1 ∧ table (index p j)=[Solid.terms (span j-1)] := by
  have h := check p j
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  tauto

theorem paid (p : Bool) (j : ℕ) : (row p j).meter=pay j := by
  rw [pay,Panel.meter,Panel.meter,(facts p j).1,(facts p j).2.2.2.1,(facts false j).1]

theorem across (p q : Bool) (i j : ℕ) : (row p i).across (row q j)=cross i j := by
  rw [cross,Panel.across,Panel.across,(facts p i).1,(facts p i).2.2.2.1,
    (facts q j).2.2.2.1,(facts false i).1]

theorem empty_bid (n : ℕ) :
    Quote n (Solid.terms n) (List.replicate n false) 0 := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,Solid.terms]
    have e : (4096*Solid.terms n+1)%4096=1 := by omega
    have r : (4096*Solid.terms n+1)/4096=Solid.terms n := by omega
    have g : permits ((4096*Solid.terms n+1)%4096) [false] := by rw [e]; decide
    have t : Quote n ((4096*Solid.terms n+1)/4096) (List.replicate n false) 0 := by
      rwa [r]
    exact .cons (by simp) g t

theorem allowed (p : Bool) (j : ℕ) :
    available (index p j) (List.replicate (span j-1) false) 0 := by
  have f := (facts p j).2.2.2.2
  rw [available,f.1,f.2]
  exact ⟨_,List.mem_cons_self,empty_bid _⟩

set_option maxRecDepth 12000 in
theorem kernel_row : span 42=48 ∧ pay 42=133 ∧ cross 42 42=120 := by decide +kernel

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
