module

public import CubicHP.Rows

/-! The two outer turns are the only cells outside the straight
    main stack. Each occupies four sites in each of two rails. -/
@[expose] public section
namespace CubicHP.Build
open Letter

def Trio.all (p : Trio) := p.ab ++ p.bc ++ p.ac

theorem Trio.bag_all (p : Trio) : bag p.all = p.total := by
  rw [all,bag_append,bag_append,total]

def before (b : Rail) (r : Crew) (x : ℤ) := rows [b,r.leave] (x-4) [H,P,P,P]
def after (b : Rail) (u : Crew) (y : ℤ) := rows [u.enter,b] (y+1) [P,P,P,H]

theorem before_low (b : Rail) (r : Crew) (x : ℤ) :
    bag (before b r x) = bag (low x b r.leave) := by
  rw [low,bag_append,bag_rev]
  simp only [before,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,bag_append,back,
    show x-14+10=x-4 by omega]

theorem after_high (b : Rail) (u : Crew) (y : ℤ) :
    bag (after b u y) = bag (high y u.enter b) := by
  rw [high,bag_append,bag_rev]
  simp only [after,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,bag_append,front]

def footprint (b : Rail) (x : ℤ) (r u : Crew) (n : List ℕ) :=
  before b r x ++ rows (r.rails b) x (core n) ++ after b u (finish x n)

variable {b : Rail} {x : ℤ} {r u : Crew} {a d n s : List ℕ} {p : Trio}

theorem Installed.footprint_perm (h : Installed b x r u a d n s p) :
    p.all.Perm (footprint b x r u n) := by
  apply Multiset.coe_eq_coe.mp
  change bag _ = bag _
  rw [Trio.bag_all,h.cover,footprint,bag_append,bag_append,before_low,after_high]
  rfl

theorem before_mem {l : Letter} {y : ℤ} {c : Rail} (h : (l,y,c) ∈ before b r x) :
    (c = b ∨ c = r.leave) ∧ x-4 ≤ y ∧ y < x := by
  obtain ⟨m,lo,hi⟩ := in_rows h
  simp only [List.length_cons,List.length_nil] at hi
  exact ⟨by simpa using m,lo,by omega⟩

theorem after_mem {l : Letter} {y : ℤ} {c : Rail} (h : (l,y,c) ∈ after b r x) :
    (c = r.enter ∨ c = b) ∧ x < y ∧ y ≤ x+4 := by
  obtain ⟨m,lo,hi⟩ := in_rows h
  simp only [List.length_cons,List.length_nil] at hi
  exact ⟨by simpa using m,by omega,by omega⟩

theorem stack_mem {l : Letter} {y : ℤ} {c : Rail} (h : (l,y,c) ∈ rows (r.rails b) x (core n)) :
    c ∈ r.rails b ∧ x ≤ y ∧ y ≤ finish x n := by
  obtain ⟨m,lo,hi⟩ := in_rows h
  rw [core_length] at hi
  exact ⟨m,lo,by unfold finish; omega⟩

end CubicHP.Build
