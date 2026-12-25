module

public import SquareHP.Recovery

/-! Decode the literal zero-based spacers in the five-row programs.
    Numbered, activation and movement slots can be recovered exactly. -/
@[expose] public section
namespace SquareHP.Rails

inductive Kind
  | plain
  | link
  | move (j : ℕ) (last : Bool)
  | code (j u : ℕ)
  | active (j : ℕ) (last : Bool)
  deriving DecidableEq

def kindAt (t a : ℕ) : Kind :=
  if a = 0 ∨ a = 39+33*t then .link
  else if a/33 ≤ t ∧ a%33 = 10 then .move (a/33) false
  else if a/33 ≤ t ∧ a%33 = 29 then .move (a/33) true
  else if a/33 ≤ t ∧ 18 ≤ a%33 ∧ a%33 ≤ 21 then .code (a/33) (a%33-18)
  else if a/33 < t ∧ a%33 = 31 then .active (a/33) false
  else if a/33 ≤ t ∧ a%33 = 0 then .active (a/33-1) true
  else .plain

theorem at_code {t j u : ℕ} (h : j ≤ t) (v : u ≤ 3) :
    kindAt t (number j u) = .code j u := by
  unfold kindAt number
  split_ifs <;> first | omega | congr 1 <;> omega

theorem at_move {t j : ℕ} (h : j ≤ t) :
    kindAt t (10+33*j) = .move j false ∧ kindAt t (29+33*j) = .move j true := by
  constructor <;> unfold kindAt <;> split_ifs <;> first | omega | (congr 1; omega)

theorem at_active {t j : ℕ} (h : j < t) :
    kindAt t (31+33*j) = .active j false ∧ kindAt t (33+33*j) = .active j true := by
  constructor <;> unfold kindAt <;> split_ifs <;> first | omega | (congr 1; omega)

theorem at_link (t : ℕ) : kindAt t 0 = .link ∧ kindAt t (39+33*t) = .link := by
  simp [kindAt]

namespace Size
variable (s : Size) (l : ℕ)

def kind (x : ℕ) :=
  let a := (x-s.baseLink)/s.pitch l
  if x = slot s.baseLink (s.pitch l) a then kindAt (s.countF l) a else .plain

theorem slot_kind (a : ℕ) : s.kind l (slot s.baseLink (s.pitch l) a) = kindAt (s.countF l) a := by
  simp [kind,slot,Nat.mul_div_cancel _ (s.pitch_pos l)]

theorem code_kind {j u : ℕ} (h : j ≤ s.countF l) (v : u ≤ 3) :
    s.kind l (codePos s.baseLink (s.pitch l) j u) = .code j u :=
  (s.slot_kind l (number j u)).trans (at_code h v)

def Unnumbered (outer : Bool) (x : ℕ) :=
  ∃ a, special outer a ∧ x = slot s.baseLink (s.pitch l) a

def KindOK (x : ℕ) : Kind → Prop
  | .plain => True
  | .link | .move _ _ => ∀ outer, s.Unnumbered l outer x
  | .active _ _ => s.Unnumbered l true x
  | .code j u => j ≤ s.countF l ∧ u ≤ 3 ∧ x = codePos s.baseLink (s.pitch l) j u

theorem kind_ok (x : ℕ) : s.KindOK l x (s.kind l x) := by
  by_cases hs : ∃ a, x = slot s.baseLink (s.pitch l) a
  · obtain ⟨a,rfl⟩ := hs
    rw [s.slot_kind]
    unfold kindAt
    split
    · intro b
      exact ⟨a,by unfold special; omega,rfl⟩
    split
    · intro b
      exact ⟨a,by unfold special; omega,rfl⟩
    split
    · intro b
      exact ⟨a,by unfold special; omega,rfl⟩
    split
    · refine ⟨by omega,by omega,?_⟩
      exact congrArg (slot s.baseLink (s.pitch l))
        (show a = number (a/33) (a%33-18) by unfold number; omega)
    split
    · exact ⟨a,by simp only [special,true_and]; omega,rfl⟩
    split
    · exact ⟨a,by unfold special; omega,rfl⟩
    · exact True.intro
  · unfold kind
    dsimp only
    rw [ite_eq_right (fun h => hs ⟨_,h⟩)]
    exact True.intro

end Size
end SquareHP.Rails
