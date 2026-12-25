module

public import CubicHP.Offsets

/-! Locate every programmed gate in every strand of the single word. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

theorem dimers_drop (d : ℕ) (v : Word) : (dimers d v).drop (5*d) = v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ,dimers]
    exact ih

theorem through_drop (qs : List ℕ) (v : Word) : (through qs v).drop (span qs) = v := by
  induction qs with
  | nil => rfl
  | cons d ds ih =>
    have e : span (d::ds) = 6+5*d+span ds := by simp only [span,List.map_cons,List.sum_cons]
    rw [e,← List.drop_drop,← List.drop_drop,through]
    change ((dimers d (through ds v)).drop (5*d)).drop (span ds) = v
    rw [dimers_drop,ih]

def At (w : Word) (start : ℕ) (qs : List ℕ) :=
  ∃ v, w.drop start = through qs (P::H::H::H::v)

variable {w : Word} {a q : ℕ} {qs : List ℕ}

theorem At.tail (h : At w a (q::qs)) : At w (a+(6+5*q)) qs := by
  obtain ⟨v,h⟩ := h
  refine ⟨v,?_⟩
  rw [← List.drop_drop,h,← List.drop_drop,through]
  exact dimers_drop _ _

theorem At.skip (p : List ℕ) (h : At w a (p++qs)) : At w (a+span p) qs := by
  induction p generalizing a with
  | nil => simpa [span] using h
  | cons d ds ih =>
    rw [List.cons_append] at h
    have k := ih h.tail
    rw [Nat.add_assoc] at k
    exact k

theorem At.front (h : At w a qs) : ∃ tail, w.drop a = P::H::H::H::tail := by
  obtain ⟨v,e⟩ := h
  cases qs with
  | nil => exact ⟨v,e⟩
  | cons q qs => exact ⟨_,e⟩

theorem At.passage (h : At w a (q::qs)) : PassageAt w (a+3) q := by
  obtain ⟨v,e⟩ := h
  unfold PassageAt
  rw [← List.drop_drop,e,through]
  cases qs <;> exact ⟨_,rfl⟩

theorem At.read (h : At w a (q::qs)) :
    ∃ i j : Idx w, i.val = a+3 ∧ j.val = a+(6+5*q)+1 ∧
      Tip i ∧ Tip j ∧ Reading i q j ∧ Reading j q i := by
  obtain ⟨i,j,ei,ej,p⟩ := h.passage.read
  obtain ⟨v,e⟩ := h.front
  have l : Hot w (a+1) := by rw [← hot_drop w a 1,e]; simp
  have m : Hot w (a+2) := by rw [← hot_drop w a 2,e]; simp
  have r : Hot w (a+3) := by rw [← hot_drop w a 3,e]; simp
  obtain ⟨k,ek,b⟩ := middle_of_three l m r
  have t : Tip i := ⟨k,.inr (by omega),b⟩
  exact ⟨i,j,ei,by omega,t,p.tip,p,p.reverse t⟩

def offset (g m : ℕ) : List Strand → Strand → ℕ
  | [], _ => 0
  | s::ss, t => span s.gates + 2 + steps g m s (ss.headD t) + offset g m ss t

theorem emit_drop (g m : ℕ) (s t : Strand) (ss : List Strand) :
    (emit g m s (t::ss)).drop (span s.gates + 2 + steps g m s t) = emit g m t ss := by
  have h : 4 ≤ steps g m s t := by unfold steps; omega
  rw [show span s.gates + 2 + steps g m s t = span s.gates + 6 + (steps g m s t-4)
      by omega, ← List.drop_drop, ← List.drop_drop, emit,through_drop]
  have len := List.length_replicate (n := steps g m s t - 4) (a := P)
  have dl := List.drop_left (l₁ := List.replicate (steps g m s t-4) P) (l₂ := emit g m t ss)
  rw [len] at dl
  exact dl

theorem word_drop (g m : ℕ) (pre : List Strand) (s : Strand) (post : List Strand) :
    (word g m (pre ++ s::post)).drop (offset g m pre s) = emit g m s post := by
  induction pre with
  | nil => rfl
  | cons t ts ih =>
    rw [offset,← List.drop_drop,List.cons_append,word]
    cases ts with
    | nil => exact emit_drop g m t s post
    | cons u us =>
      rw [List.cons_append, List.headD_cons, emit_drop]
      exact ih

theorem located (g m : ℕ) (pre : List Strand) (s : Strand) (post : List Strand) :
    At (word g m (pre ++ s::post)) (offset g m pre s) s.gates := by
  unfold At
  rw [word_drop]
  cases post <;> exact ⟨_,rfl⟩

end CubicHP.Spell
