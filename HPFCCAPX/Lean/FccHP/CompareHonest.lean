module

public import FccHP.CompareSystem
public import FccHP.TableSize

/-! A satisfying source assignment extends to every report and every pin. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A] (H : Channel A)

def honest (t : ℕ) (f : V → A) : Assignment A m N t
  | .inl x => truth (motion S) (replicated S f) x
  | .inr j => tag H t (bits S f j)

def visible (f : V → A) : Node m N → Table.Bit
  | .inl _ => 0
  | .inr j => bits S f j

omit [DecidableEq A] in
theorem legal (t : ℕ) (f : V → A) :
    Table.Network.agrees (pins A m N t H) (honest S H t f) (visible S f) := by
  rintro (x|j) k h
  · simp [pins] at h
  have e : tag H t = k := Option.some.inj h
  rw [← e]
  rfl

omit [DecidableEq A] in
theorem passes_check (w : Assignment A m N t) (e : Side m N t) :
    (checkGraph S H t).holds w e ↔
    S.read e.1.1 (opinion (motion S) (reports w) (reserved e.1) e.2) = raw H w e.1.1 := by
  change (if S.read e.1.1 (opinion (motion S) (reports w) (reserved e.1) e.2) =
    raw H w e.1.1 then (1:Table.Bit) else 0) = 1 ↔ _
  simp

omit [DecidableEq A] in
theorem honest_check (pos : 0 < t) (f : V → A) (e : Side m N t) :
    (checkGraph S H t).holds (honest S H t f) e := by
  rw [passes_check,opinion]
  change S.read e.1.1 (vote (motion S) (truth (motion S) (replicated S f)) (reserved e.1)
      e.2.1 (cut e.2.1 e.2.2.1)) = extract H (tag (I := Tags) H t (bits S f e.1.1))
  rw [vote_truth (motion S) (involution _ _),tagged H pos,replicated,input_owner]
  rfl

theorem extend (pos : 0 < t) (f : V → A) (ok : ∀ i, S.graph.holds f i) :
    ∀ i, (network S H t).holds (honest S H t f) i := by
  rintro (⟨e,j⟩|e)
  · exact extends_assignment (partner m N) (equality S) (rule S) (replicated S f)
      (Normalize.complete S f ok) e
  exact honest_check S H pos f e

end FccHP.Compare
