module

public import FccHP.PacketStream

/-! The full single-word compiler given the two endpoint bit strings
for each edge and packet. Physical order in the output is fixed
before any packing or folding choices. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}

abbrev EdgeData (bits p g : ℕ) := Fin g → Fin p → Bits bits × Bits bits

structure Family (bits p g : ℕ) where
  ab : EdgeData bits p g
  bc : EdgeData bits p g
  ac : EdgeData bits p g

namespace Family
variable (f : Family bits p g)

def outer (f : Family bits p g) (i : Fin (2*g)) (z : Fin p) : Outer bits :=
  if h : i.val < g then
    let u := f.ab ⟨i.val,h⟩ z
    ⟨true,u.1,u.2⟩
  else
    let u := f.bc ⟨i.val-g,by omega⟩ z
    ⟨false,u.1,u.2⟩

def centerRole (f : Family bits p g) (i : Fin g) (z : Fin p) : Actions bits :=
  fun j => acRole ((f.ac i z).1 j) ((f.ac i z).2 j)

def outerList (f : Family bits p g) (pos : 0 < bits) (i : Fin (2*g)) :=
  stream (fun z => packet pos (f.outer i z).role)

def centerList (f : Family bits p g) (pos : 0 < bits) (i : Fin g) :=
  stream (fun z => packet pos (f.centerRole i z))

def idleList (pos : 0 < bits) (p : ℕ) := stream (fun _ : Fin p => idle pos)

def lists (f : Family bits p g) (pos : 0 < bits) :=
  List.ofFn (f.outerList pos) ++ List.ofFn (f.centerList pos) ++
    List.replicate (7*g) (idleList pos p)

def word (f : Family bits p g) (pos : 0 < bits) : Word :=
  write bits pos p g (f.lists pos)

theorem outer_ab (i : Fin g) (z : Fin p) :
    f.outer ⟨i.val,by omega⟩ z = ⟨true,(f.ab i z).1,(f.ab i z).2⟩ := by
  simp [outer,i.isLt]

theorem outer_bc (i : Fin g) (z : Fin p) :
    f.outer ⟨g+i.val,by omega⟩ z = ⟨false,(f.bc i z).1,(f.bc i z).2⟩ := by
  simp [outer,show ¬g+i.val < g by omega]

theorem count (pos : 0 < bits) : (f.lists pos).length = 10*g := by
  simp [lists]
  omega

theorem valid (pos : 0 < bits) (x : List (Tag (period bits))) (h : x ∈ f.lists pos) :
    (seven bits pos).Legal x ∧ x.length ≤ limit bits p := by
  rw [lists,List.mem_append,List.mem_append,List.mem_ofFn,List.mem_ofFn,
    List.mem_replicate] at h
  rcases h with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨_,rfl⟩
  · exact ⟨stream_legal _ (fun _ => packet_span _),stream_size _ (fun _ => packet_span _)⟩
  · exact ⟨stream_legal _ (fun _ => packet_span _),stream_size _ (fun _ => packet_span _)⟩
  · exact ⟨stream_legal _ (fun _ => idle_span),stream_size _ (fun _ => idle_span)⟩

theorem bounds (pos : 0 < bits) :
    (f.word pos).length ≤ 10*g*(limit bits p*(2*cap bits+1)+(spacing bits p g-1)) ∧
    (hs (f.word pos)).card ≤ 10*g*(limit bits p*(cap bits+1)) ∧
    pieceSeeds (f.word pos) (base bits) (cap bits) = ∅ ∧
    (programSeeds (f.word pos) (seven bits pos)).card ≤ 20*g :=
  statistics (f.count pos) (fun x h => (f.valid pos x h).1) (fun x h => (f.valid pos x h).2)

end Family
end FccHP.Seven
