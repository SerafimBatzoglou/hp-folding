module

public import FccHP.PlanLoss

/-! Index the compiler in its given order. Positive packet counts
ensure a straight private copy has distinct ends. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}

def entry (F : Family bits p g) (pos : 0 < bits) (t : Fin (10*g)) :=
  (F.lists pos)[t.val]'(by rw [F.count pos]; omega)

theorem entry_exact (F : Family bits p g) (pos : 0 < bits) :
    List.ofFn (entry F pos) = F.lists pos := by
  apply List.ext_getElem
  · rw [List.length_ofFn,F.count]
  · intro j i l
    rw [List.getElem_ofFn]
    rfl

theorem entry_size (F : Family bits p g) (pos : 0 < bits) (t : Fin (10*g)) :
    (entry F pos t).length ≤ limit bits p :=
  (F.valid pos _ (List.getElem_mem _)).2

theorem cycle_long {xs : List (Tag (period bits))} (h : Cycle pos d xs) :
    2 ≤ ((seven bits pos).strand xs).length := by
  cases xs with
  | nil => have := h.first; simp at this
  | cons t xs =>
    rw [strand_cons,List.length_append,visit_length]
    have := (seven bits pos).half_pos t
    omega

theorem entry_long (F : Family bits p g) (pos : 0 < bits) (hp : 0 < p)
    (t : Fin (10*g)) : 2 ≤ ((seven bits pos).strand (entry F pos t)).length := by
  have m : entry F pos t ∈ F.lists pos := List.getElem_mem _
  generalize entry F pos t = x at *
  rw [Family.lists,List.mem_append,List.mem_append,List.mem_ofFn,List.mem_ofFn,
    List.mem_replicate] at m
  rcases m with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨_,rfl⟩
  · exact cycle_long (cycle_stream (d := 0) hp _ (fun _ => (packet_span _).block))
  · exact cycle_long (cycle_stream (d := 0) hp _ (fun _ => (packet_span _).block))
  · exact cycle_long (cycle_stream (d := 1) hp _ (fun _ => idle_span.block))

end FccHP.Stack
