module
public import TriAPX.SpellCount

/-! The three blocks in a triple are a singleton, a positive marker,
and another singleton. The marker starts three indices after the first H. -/
@[expose] public section
namespace TriAPX

structure Triples (α : Type) where
  s : ℕ
  pos : α → ℕ
  tag : α → ℕ
  positive : ∀ a, 0 < tag a
  stop : ∀ a, pos a + 4*tag a + 6 ≤ s
  apart : ∀ a b, a ≠ b →
    pos a + 4*tag a + 9 ≤ pos b ∨ pos b + 4*tag b + 9 ≤ pos a

namespace Triples
variable {α : Type} (B : Triples α)

def startAt (x : α × Fin 3) :=
  B.pos x.1 + 3*x.2.val + if x.2 = 2 then 4*B.tag x.1 else 0

def label (x : α × Fin 3) := if x.2 = 1 then B.tag x.1 else 0

theorem rangeAt (x : α × Fin 3) :
    B.pos x.1 ≤ B.startAt x ∧ B.startAt x+4*B.label x ≤ B.pos x.1+4*B.tag x.1+6 := by
  rcases x with ⟨a,i⟩
  fin_cases i <;> simp [startAt,label] <;> omega

theorem gaps (x y : α × Fin 3) (h : x ≠ y) :
    B.startAt x + 4*B.label x + 3 ≤ B.startAt y ∨
    B.startAt y + 4*B.label y + 3 ≤ B.startAt x := by
  by_cases eq : x.1 = y.1
  · rcases x with ⟨a,i⟩
    rcases y with ⟨b,j⟩
    change a = b at eq
    subst b
    fin_cases i <;> fin_cases j <;> simp [startAt,label] at h ⊢ <;> omega
  have := B.rangeAt x
  have := B.rangeAt y
  have := B.apart _ _ eq
  omega

def spelling : Spelling (α × Fin 3) where
  s := B.s
  pos := B.startAt
  label := B.label
  stop x := (B.rangeAt x).2.trans (B.stop _)
  apart := B.gaps

variable [Fintype α]

abbrev word := B.spelling.word
def mark (a : α) : Idx B.word := B.spelling.first (a,1)

theorem mark_val (a : α) : (B.mark a).val = B.spelling.pad + (B.pos a + 3) := by
  rw [mark,B.spelling.first_val,Spelling.base]
  change _ + B.startAt (a,1) = _
  simp [startAt]

theorem mark_inj : Function.Injective B.mark := by
  intro a b e
  exact congrArg Prod.fst (B.spelling.first_inj e)

theorem mark_size (a : α) : (block B.word (B.mark a)).card = 2*B.tag a+1 := by
  exact B.spelling.block_size (a,1)

theorem markers_iff {i : Idx B.word} : i ∈ markers B.word ↔ ∃ a, i = B.mark a := by
  rw [B.spelling.marker_iff]
  constructor
  · rintro ⟨⟨a,j⟩,eq,t⟩
    change 0 < B.label (a,j) at t
    have e : j = 1 := by
      by_contra ne
      simp [label,ne] at t
    subst j
    exact ⟨a,eq⟩
  rintro ⟨a,rfl⟩
  exact ⟨(a,1),rfl,B.positive a⟩

theorem marker (a : α) : B.mark a ∈ markers B.word := B.markers_iff.mpr ⟨a,rfl⟩

theorem matching {i : Idx B.word} {a : α} (h : i ∈ markers B.word) :
    (block B.word (B.mark a)).card = (block B.word i).card ↔
      ∃ b, i = B.mark b ∧ B.tag a = B.tag b := by
  obtain ⟨b,rfl⟩ := B.markers_iff.mp h
  rw [B.mark_size,B.mark_size]
  constructor
  · intro e
    exact ⟨b,rfl,by omega⟩
  rintro ⟨c,e,u⟩
  obtain rfl := B.mark_inj e
  rw [u]

end Triples
end TriAPX
