module

public import CubicHP.StackGateRows

/-! A right-to-left pass converts the logical gates into the three physical traversals. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

structure Tail where
  pending : List ℕ
  rest : List ℕ

def Tail.finish (s : Tail) := passes s.pending ++ s.rest

def Tail.feed (s : Tail) (a : Gate) : Tail :=
  if a.hit then ⟨[],2::s.finish⟩ else ⟨a.width::s.pending,s.rest⟩

def scan : List Gate → Tail
  | [] => ⟨[],[]⟩
  | a::l => (scan l).feed a

theorem invariant (l : List Gate) (acc : List ℕ) :
    supplyAux acc l = passes (acc.reverse ++ (scan l).pending) ++ (scan l).rest := by
  induction l generalizing acc with
  | nil => simp [supplyAux,scan]
  | cons a l ih =>
    cases e : a.hit <;> simp [scan,Tail.feed,Tail.finish,supplyAux,e,ih]

theorem finish_eq (l : List Gate) : (scan l).finish = supplyAux [] l := by
  simpa [Tail.finish] using (invariant l []).symm

def widths (l : List ℕ) := tableBits (l.map unary)
def Tail.bits (s : Tail) := pairBits (widths s.pending) (widths s.rest)

theorem lengths (l : List Gate) :
    3*(scan l).pending.length + (scan l).rest.length = 3*l.length := by
  have e := congrArg List.length (finish_eq l)
  simp only [Tail.finish,passes,List.length_append,List.length_reverse,List.length_cons,
    List.length_nil,supplyAux_length] at e
  omega

theorem bound (l : List ℕ) (h : ∀ i ∈ l, i ≤ 2) : (widths l).length ≤ 7*l.length + 1 := by
  have b := records_bound (l.map unary) 2 (by
    intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    simpa only [unary_length] using h i m)
  simp only [widths,tableBits,pairBits_length,unary_length,List.length_map] at *
  omega

theorem space (l : List Gate) (h : ∀ a ∈ l, a.width = 0 ∨ a.width = 2) :
    (scan l).bits.length ≤ 21*l.length + 4 := by
  have small (i : ℕ) (m : i ∈ (scan l).finish) : i ≤ 2 := by
    rw [finish_eq] at m
    have := supply_range [] l (by simp) h i m
    omega
  have a := bound (scan l).pending (fun i m => small i (by simp [Tail.finish,passes,m]))
  have b := bound (scan l).rest (fun i m => small i (by simp [Tail.finish,m]))
  have c := lengths l
  rw [Tail.bits,pairBits_length]
  omega

end CubicHP.Machine.Stack.Weave
