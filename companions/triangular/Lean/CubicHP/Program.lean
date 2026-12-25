module

public import CubicHP.Shuttle

/-! Simultaneously read both data programs and the supply intervals.
    Each supply event has exactly one active data strand. -/
@[expose] public section
namespace CubicHP.Build

def stroke (event data : Side) := if event = data then 4 else 2

inductive Program : List ℕ → List ℕ → List ℕ → List ℕ → Prop where
  | last {l} (plain : Plain l) : Program l l l (passes l)
  | more {l a d n s} (plain : Plain l) (side : Side) (tail : Program a d n s) :
      Program (l ++ stroke side .AB :: a) (l ++ stroke side .BC :: d)
        (l ++ 2::n) (passes l ++ 2::s)

inductive Sync : List Gate → List ℕ → List ℕ → Prop where
  | nil : Sync [] [] []
  | quiet {gs a d q} (tail : Sync gs a d) : Sync (⟨q,false⟩::gs) (q::a) (q::d)
  | event {gs a d} (side : Side) (tail : Sync gs a d) :
      Sync (trigger::gs) (stroke side .AB::a) (stroke side .BC::d)

variable {gs ts : List Gate} {a d u v s : List ℕ} {B : ℕ}

theorem Sync.append (p : Sync gs a d) (q : Sync ts u v) :
    Sync (gs ++ ts) (a ++ u) (d ++ v) := by
  induction p with
  | nil => exact q
  | quiet _ ih => exact .quiet ih
  | event side _ ih => exact .event side ih

theorem Sync.skip (l : List ℕ) (h : Sync (inactive l ++ gs) a d) :
    ∃ u v, a = l ++ u ∧ d = l ++ v ∧ Sync gs u v := by
  induction l generalizing a d with
  | nil => exact ⟨a,d,rfl,rfl,h⟩
  | cons q l ih =>
    change Sync (⟨q,false⟩ :: (inactive l ++ gs)) a d at h
    cases h with
    | quiet p =>
      obtain ⟨u,v,rfl,rfl,t⟩ := ih p
      exact ⟨u,v,rfl,rfl,t⟩

theorem inactive_width (l : List ℕ) : (inactive l).map Gate.width = l := by
  simp [inactive,Function.comp_def]

theorem Sync.program (p : Layout B gs s) (h : Sync gs a d) :
    Program a d (gs.map Gate.width) s := by
  induction p generalizing a d with
  | @last l plain _ =>
    obtain ⟨u,v,rfl,rfl,base⟩ := Sync.skip l (gs := []) (by simpa using h)
    cases base
    rw [List.append_nil,inactive_width]
    exact .last plain
  | @more l ds gs plain _ _ ih =>
    obtain ⟨u,v,rfl,rfl,e⟩ := Sync.skip l h
    rw [List.map_append,inactive_width,List.map_cons]
    cases e with
    | event side rest => exact .more plain side (ih rest)

end CubicHP.Build
