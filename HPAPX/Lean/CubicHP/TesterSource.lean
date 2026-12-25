module

public import CubicHP.Tester

/-! Test a circuit whose accepting strings are encoded witnesses.
    Only the designated bits are passed to the correcting decoder. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

variable {J k : ℕ} {W : Type} {l m d t : Fin J → ℕ}
  (I : Threshold.Instance W) (T : ∀ i, Tests (l i) (m i) k)
  (C : ∀ i, Codec (d i) (t i)) (restore : ∀ i, Assignment (d i) → W)
  (inputs : ∀ i, Fin (t i) → Fin (m i))

def encoded (u v : ℕ) (i : Fin J) (x : Assignment (t i)) :=
  ∃ b, I.test u v i.val (restore i b) = true ∧ x = (C i).encode b

def retrieve (i : Fin J) (y : Assignment (m i)) :=
  restore i ((C i).decode (y ∘ inputs i))

structure Tested (R u v : ℕ) : Prop where
  length : ∀ i, 0 < t i
  represents : ∀ i : Fin J, (∃ x, I.test u v i.val x = true) →
    ∃ b, I.test u v i.val (restore i b) = true
  tester : ∀ i, Tester (T i) (inputs i) (encoded I C restore u v i) R

theorem source {R u v : ℕ} (h : Tested I T C restore inputs R u v) :
    TestSource I T (retrieve C restore inputs) (32*R) u v := by
  have yes (i : Fin J) (a : ∃ x, I.test u v i.val x = true) :
      ∃ x, encoded I C restore u v i x := by
    obtain ⟨b,hb⟩ := h.represents i a
    exact ⟨_,b,hb,rfl⟩
  constructor
  · exact fun i => (h.tester i).positive
  · intro i a
    obtain ⟨x,hx⟩ := yes i a
    obtain ⟨y,_,ok⟩ := (h.tester i).complete x hx
    exact ⟨y,ok⟩
  · intro i a y few
    obtain ⟨_,⟨b,pass,rfl⟩,le⟩ := (h.tester i).sound (yes i a) y
    unfold retrieve
    rw [(C i).correct b _ (near le few (h.length i))]
    exact pass

end CubicHP.Constraint
