module

public import HP3D.TrimData

/-! The source-removal rank can only increase. If it does not increase, the candidate inverse on the final arc table must recover the input. -/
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

namespace Trim

abbrev Node := Fin 784
abbrev Edge := Fin 2621
def vertex (v : Vertex) :=
  1*(v 0).toNat +
  2*(v 1).toNat +
  4*(v 2).toNat +
  8*(v 3).toNat +
  16*(v 4).toNat +
  32*(v 5).toNat +
  64*(v 6).toNat +
  128*(v 7).toNat +
  256*(v 8).toNat +
  512*(v 9).toNat
def stateNo (s : State) := 2*vertex s.1+s.2.toNat
def rank (s : State) := (ranks >>> (3*stateNo s)) % 8
def node (s : State) : Node := ⟨(vertexIds >>> (10*stateNo s)) % 1024 % 784,by omega⟩

def idOf (a : Lift) := 2*a.1.val+a.2.toNat

def code (a : Lift) : Edge :=
  ⟨(toIndex >>> (12*idOf a)) % 4096 % 2621,by omega⟩

def restore (j : Edge) : Lift :=
  let k := (toLift >>> (12*j.val)) % 4096
  (⟨k/2 % width, Nat.mod_lt _ (by decide)⟩,decide (k%2=1))

def test (a : Lift) :=
  decide (rank (graph.tail a) < rank (graph.head a)) ||
    (decide (rank (graph.tail a) = rank (graph.head a)) && decide (restore (code a) = a))

def entry (n : ℕ) := if h : n < width then test (⟨n,h⟩,false) && test (⟨n,h⟩,true) else false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
theorem checked : (List.range width).all entry := by decide +kernel

theorem valid (a : Lift) :
    rank (graph.tail a) < rank (graph.head a) ∨
    rank (graph.tail a) = rank (graph.head a) ∧ restore (code a) = a := by
  obtain ⟨⟨n,h⟩,b⟩ := a
  have t := List.all_eq_true.mp checked n (List.mem_range.mpr h)
  rw [entry,dite_eq_left h,Bool.and_eq_true] at t
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  cases b
  · exact t.1
  exact t.2

end Trim

end Quotient

end Batch
end Local
end
end HP3D.Profile
