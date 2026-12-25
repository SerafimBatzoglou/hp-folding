module

public import CubicHP.Deficit

/-! Local syntax of the actual emitted list of letters, independent of any fold. -/
@[expose] public section
namespace CubicHP
open Letter

def Hot (w : Word) (i : ℕ) := w[i]? = some H

@[simp] theorem hot_zero (a : Letter) (w : Word) : Hot (a::w) 0 ↔ a = H := by
  simp [Hot]

@[simp] theorem hot_succ (a : Letter) (w : Word) (i : ℕ) :
    Hot (a::w) (i+1) ↔ Hot w i := by simp [Hot]

/-- Rule out HPH, PHP and HHHH at every offset. -/
def Windows (w : Word) := ∀ i,
    (Hot w i → Hot w (i+2) → Hot w (i+1)) ∧
    (Hot w (i+1) → Hot w i ∨ Hot w (i+2)) ∧
    (Hot w i → Hot w (i+1) → Hot w (i+2) → ¬ Hot w (i+3))

structure Syntax (w : Word) : Prop where
  first : ¬ Hot w 0
  last : ∀ i, Hot w i → i+1 < w.length
  win : Windows w

variable {w : Word}

private theorem all_cases {q : ℕ → Prop} :
    (∀ i, q i) ↔ q 0 ∧ ∀ i, q (i+1) :=
  ⟨fun h => ⟨h 0,fun i => h (i+1)⟩,fun h i => Nat.casesOn i h.1 h.2⟩

theorem windows_cons (a : Letter) (w : Word) :
    Windows (a::w) ↔
    (a = H → Hot w 1 → Hot w 0) ∧ (Hot w 0 → a = H ∨ Hot w 1) ∧
    (a = H → Hot w 0 → Hot w 1 → ¬ Hot w 2) ∧ Windows w := by
  unfold Windows
  rw [all_cases]
  simp only [hot_zero, hot_succ, and_assoc]

def Ends (w : Word) := ∀ i, Hot w i → i+1 < w.length

theorem ends_cons (a : Letter) (w : Word) : Ends (a::w) ↔
    (a = H → 0 < w.length) ∧ Ends w := by
  unfold Ends
  rw [all_cases]
  simp

theorem Syntax.pad (h : Syntax w) : Syntax (P::w) := by
  refine ⟨by simp, (ends_cons ..).mpr ⟨by simp,h.last⟩,?_⟩
  rw [windows_cons]
  simp [h.first,h.win]

theorem Syntax.pads (h : Syntax w) (n : ℕ) : Syntax (List.replicate n P ++ w) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [List.replicate_succ] using ih.pad

theorem Syntax.two (h : Syntax w) : Syntax (P::H::H::P::P::w) := by
  have he : Ends w := h.last
  refine ⟨by simp,show Ends _ from ?_,?_⟩
  · simp [ends_cons, he]
  · simp [windows_cons,h.win,h.first]

theorem Syntax.three (h : Syntax w) : Syntax (P::H::H::H::P::P::w) := by
  have he : Ends w := h.last
  refine ⟨by simp,show Ends _ from ?_,?_⟩
  · simp [ends_cons, he]
  · simp [windows_cons,h.win,h.first]

theorem final_triple : Syntax [P,H,H,H,P] := by
  have ew : Windows [] := by simp [Windows,Hot]
  have ee : Ends [] := by simp [Ends,Hot]
  refine ⟨by simp,show Ends _ from ?_,?_⟩
  · simp [ends_cons, ee]
  · simp [windows_cons,ew,Hot]

@[simp] theorem hot_val (i : Idx w) : Hot w i.val ↔ i ∈ hs w := by
  simp [Hot]

theorem Syntax.capped (h : Syntax w) : Capped w := by
  intro i hi
  have a := (hot_val i).mpr hi
  have n : i.val ≠ 0 := fun e => h.first (e ▸ a)
  exact ⟨Nat.pos_of_ne_zero n,h.last _ a⟩

theorem Syntax.priv (h : Syntax w) : PrivateP w := by
  intro p hp i hi j hj ip jp
  have no : ¬ Hot w p.val := by rw [hot_val,mem_hs,hp]; decide
  have a := (hot_val i).mpr hi
  have b := (hot_val j).mpr hj
  unfold Along at ip jp
  by_cases eq : i.val = j.val
  · exact Fin.ext eq
  exfalso
  apply no
  rcases lt_or_gt_of_ne eq with lt|gt
  · rw [show p.val = i.val+1 by omega]
    exact (h.win _).1 a (by rwa [show i.val+2 = j.val by omega])
  · rw [show p.val = j.val+1 by omega]
    exact (h.win _).1 b (by rwa [show j.val+2 = i.val by omega])

end CubicHP
