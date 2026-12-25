module
public import TriAPX.AnchorText

/-! Pair every wall visit with its copy in the insert, which is
given in near-to-far order. The two lists may interleave there. -/
@[expose] public section
namespace TriAPX.Patch.Anchors
open Slots
variable {k : ℕ} {S : GuardScale k} {A : Anchors S}

structure Insert (A : Anchors S) where
  data : Triples A.Key
  label : ∀ a, data.tag a = A.tag a
  order : ∀ f (i j : Fin (A.n f)), i < j → data.pos ⟨f,i⟩ < data.pos ⟨f,j⟩

namespace Insert
variable (I : A.Insert)

abbrev T := A.timing I.data.s
abbrev M := A.schedule I.data.s
def inner (a : A.Key) := I.T.offset+I.data.mirror.pos a
def edge (a : A.Key) := I.inner a+4*A.tag a+6

theorem inside (a : A.Key) :
    I.T.offset ≤ I.inner a ∧ I.edge a ≤ I.T.offset+I.data.s := by
  have h := I.data.mirror.stop a
  change _ + 4*I.data.tag a + 6 ≤ I.data.s at h
  rw [I.label] at h
  unfold edge inner
  omega

theorem margins (a : A.Key) :
    I.M.finish 1 false+2 ≤ I.inner a ∧ I.edge a+2 ≤ I.M.ar := by
  have h := I.inside a
  exact I.T.internal h.1 h.2

theorem middle (a : A.Key) :
    I.M.b+2 ≤ I.inner a ∧ I.edge a+2 ≤ I.M.ar := by
  have low (M : Schedule k) : M.b ≤ M.finish 1 false := Nat.le_add_right _ _
  have := I.margins a
  have := low I.M
  omega

theorem reverse_order {a b : A.Key} (h : I.data.pos a < I.data.pos b) :
    I.edge b + 3 ≤ I.inner a := by
  have u := I.data.apart a b (by rintro rfl; omega)
  have v := I.data.stop a
  have w := I.data.stop b
  unfold edge inner
  simp only [Triples.mirror]
  rw [←I.label]
  omega

theorem away (a b : A.Key) :
    A.last I.data.s a + 3 ≤ I.inner b ∨ I.edge b+3 ≤ A.start I.data.s a := by
  have t : A.last I.data.s a + 2 ≤ I.M.b ∨ I.M.ar + 2 ≤ A.start I.data.s a :=
    A.outside I.data.s a
  have := I.middle b
  omega

theorem valid (a : A.Key) : A.last I.data.s a ≤ I.M.s ∧ I.edge a ≤ I.M.s := by
  have := A.time_bounds I.data.s a
  have := A.window I.data.s a
  have := I.middle a
  have h (M : Schedule k) : M.ar ≤ M.s :=
    (Nat.le_add_right _ _).trans (M.room 0 true)
  have := h I.M
  unfold M at *
  omega

-- Split the four combinations before specializing the marker positions.
-- This keeps the definitional reductions on arbitrary naturals and bits.
private theorem combine {α : Type} (x y d : α → ℕ)
    (xx : ∀ a b, a ≠ b → x a + d a + 9 ≤ x b ∨ x b + d b + 9 ≤ x a)
    (yy : ∀ a b, a ≠ b → y a + d a + 9 ≤ y b ∨ y b + d b + 9 ≤ y a)
    (xy : ∀ a b, x a + d a + 9 ≤ y b ∨ y b + d b + 9 ≤ x a)
    (a b : α × Bool) (ne : a ≠ b) :
    let pos := fun z : α × Bool => if z.2 then x z.1 else y z.1
    pos a + d a.1 + 9 ≤ pos b ∨ pos b + d b.1 + 9 ≤ pos a := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  cases u <;> cases v
  · exact yy a b (fun h => ne (congrArg (fun z => (z,false)) h))
  · exact (xy b a).symm
  · exact xy a b
  · exact xx a b (fun h => ne (congrArg (fun z => (z,true)) h))

private theorem finishGap (a b c d : ℕ)
    (g : a+c+6+3 ≤ b ∨ b+d+6+3 ≤ a) :
    a+c+9 ≤ b ∨ b+d+9 ≤ a := g

private theorem shifted (a b : A.Key) (ne : a ≠ b) :
    I.inner a + 4*A.tag a + 9 ≤ I.inner b ∨ I.inner b + 4*A.tag b + 9 ≤ I.inner a := by
  have g := I.data.mirror.apart a b ne
  change I.data.mirror.pos a+4*I.data.tag a+9 ≤ I.data.mirror.pos b ∨
    I.data.mirror.pos b+4*I.data.tag b+9 ≤ I.data.mirror.pos a at g
  rw [I.label,I.label] at g
  unfold inner
  omega

def text : Triples (A.Key × Bool) where
  s := I.M.s
  pos a := if a.2 then A.start I.data.s a.1 else I.inner a.1
  tag a := A.tag a.1
  positive a := lt_trans (by decide : 0 < 88) (A.palette _).1
  stop := by
    rintro ⟨a,t⟩
    cases t
    · exact (I.valid a).2
    exact (I.valid a).1
  apart := by
    exact combine (A.start I.data.s) I.inner (fun a => 4*A.tag a)
      (fun a b ne => finishGap _ _ _ _ (A.apart I.data.s a b ne))
      I.shifted (fun a b => finishGap _ _ _ _ (I.away a b))

end Insert
end TriAPX.Patch.Anchors
