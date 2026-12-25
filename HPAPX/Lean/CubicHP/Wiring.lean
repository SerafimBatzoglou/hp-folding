module

public import CubicHP.Spaced

/-! Contract for a connector between any output and any input.
    Only pairs with distinct source and target indices need to coexist. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell
abbrev Route := Placed → Placed → Piece

def padding (g m : ℕ) (t u : Placed) := List.replicate (Spell.steps g m t.source u.source - 3) P

structure Routing (g m : ℕ) (ts : List Placed) (J : Route) : Prop where
  link : ∀ t ∈ ts, ∀ u ∈ ts, Connect (J t u) (padding g m t u) t.stop u.start
  single : ∀ t ∈ ts, ∀ u ∈ ts, Single (J t u)
  away : ∀ t ∈ ts, ∀ u ∈ ts, ∀ v ∈ ts, ∀ a ∈ J t u, ∀ b ∈ v.padded, a.2 ≠ b.2
  apart : ∀ t ∈ ts, ∀ u ∈ ts, ∀ v ∈ ts, ∀ w ∈ ts, t ≠ v → u ≠ w →
    ∀ a ∈ J t u, ∀ b ∈ J v w, a.2 ≠ b.2

def wire (J : Route) (t : Placed) : List Placed → Piece
  | [] => t.padded
  | u::us => t.padded ++ J t u ++ wire J u us

variable {g m : ℕ} {J : Route} {t : Placed} {ts : List Placed}

theorem Routing.tail (h : Routing g m (t::ts) J) : Routing g m ts J where
  link a x b y := h.link a (by simp [x]) b (by simp [y])
  single a x b y := h.single a (by simp [x]) b (by simp [y])
  away a x b y c z := h.away a (by simp [x]) b (by simp [y]) c (by simp [z])
  apart a x b y c z d v := h.apart a (by simp [x]) b (by simp [y]) c (by simp [z]) d (by simp [v])

theorem in_wire {a : Cell} (h : a ∈ wire J t ts) :
    (∃ u ∈ t::ts, a ∈ u.padded) ∨ ∃ u ∈ t::ts, ∃ v ∈ ts, a ∈ J u v := by
  induction ts generalizing t with
  | nil => exact .inl ⟨t,by simp,h⟩
  | cons u us ih =>
    rw [wire,List.mem_append,List.mem_append] at h
    rcases h with (p|p)|p
    · exact .inl ⟨t,by simp,p⟩
    · exact .inr ⟨t,by simp,u,by simp,p⟩
    · rcases ih p with ⟨v,k,m⟩|⟨v,k,w,q,m⟩
      · exact .inl ⟨v,List.mem_cons_of_mem _ k,m⟩
      · exact .inr ⟨v,List.mem_cons_of_mem _ k,w,List.mem_cons_of_mem _ q,m⟩

theorem wire_keeps (J : Route) (t : Placed) (ts : List Placed) :
    contents (t::ts) ⊆ wire J t ts := by
  induction ts generalizing t with
  | nil =>
    intro a ha
    simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ha
    exact part_mem.mpr (.inr (.inr ha))
  | cons u us ih =>
    intro a ha
    rw [wire,List.mem_append,List.mem_append]
    rcases List.mem_append.mp ha with here|later
    · exact .inl (.inl (part_mem.mpr (.inr (.inr here))))
    · exact .inr (ih u later)

end CubicHP.Build
