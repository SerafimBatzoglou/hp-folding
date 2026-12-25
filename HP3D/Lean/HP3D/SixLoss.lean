module

public import HP3D.SixDensity

/-! Every lost request can be charged to the gaps of one initial or final subword. Their column spans are bounded by the corresponding geometric margins. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

variable {l : Line} {w : Gaps} {f : Gaps → ℕ}

theorem Skip.before (h : Skip w) (a b : Gaps) :
    Columns.span (a++w++b) = Columns.span a + Columns.span b := by
  obtain ⟨s,e,g⟩ := h.sizes
  rw [Columns.span,g,total,total,e.null,add_zero]
  rfl

theorem single_width (c : Chunk) : Columns.span (solid c.m) = c.n := by
  rw [Columns.span,single (by have := c.large; omega)]
  simp [emitted,Chunk.n]

theorem charge (p : ∀ a, f a ≤ a.length) (l : Line) (g : ℤ → Bool) (x : ℤ) :
    along x (served g f) l ≤ l.word.length := by
  induction l generalizing x with
  | last => exact Nat.zero_le _
  | cons c w l ih =>
    rw [along,Line.word,List.length_append,List.length_append,served]
    have := ih (x+c.n)
    have := p w
    split <;> omega

def early (s u : ℤ) := decide (u+1 < s)
def late (s u : ℤ) := decide (s < u+1)

theorem none_early {s x : ℤ} (h : s ≤ x) :
    along x (served (early s) f) l = 0 := by
  induction l generalizing x with
  | last => rfl
  | cons c w l ih =>
    simp [along,served,early,show ¬ x+c.n < s by omega,ih (x:=x+c.n) (by omega)]

theorem left_loss (h : Exact l) (p : ∀ a, f a ≤ a.length) (x s : ℤ) :
    ∃ a b, l.word=a++b ∧ Columns.span a ≤ (s-x).toNat ∧
      along x (served (early s) f) l ≤ a.length := by
  induction l generalizing x with
  | last c => exact ⟨[],_,rfl,Nat.zero_le _,le_rfl⟩
  | cons c w l ih =>
    simp only [along,served,early,sub_add_cancel,decide_eq_true_eq,Line.word]
    split
    · obtain ⟨a,b,e,u,d⟩ := ih h.2 (x+c.n)
      refine ⟨solid c.m++w++a,b,by simp [e],?_,?_⟩
      · rw [h.1.before,single_width]
        omega
      rw [List.length_append,List.length_append]
      have := p w
      omega
    exact ⟨[],_,rfl,Nat.zero_le _,by rw [none_early (by omega),zero_add]; exact le_rfl⟩

theorem right_loss (h : Exact l) (p : ∀ a, f a ≤ a.length) (x s : ℤ) :
    ∃ a b, l.word=a++b ∧ Columns.span b ≤ (x+l.len-s).toNat ∧
      along x (served (late s) f) l ≤ b.length := by
  induction l generalizing x with
  | last c => exact ⟨_,[],(List.append_nil _).symm,Nat.zero_le _,le_rfl⟩
  | cons c w l ih =>
    simp only [along,served,late,sub_add_cancel,decide_eq_true_eq,Line.word,Line.len]
    split
    · refine ⟨solid c.m,w++l.word,List.append_assoc ..,?_,?_⟩
      · have t := h.1.before [] l.word
        rw [List.nil_append,h.2.width] at t
        rw [t,show Columns.span []=0 from rfl]
        omega
      rw [List.length_append]
      exact Nat.add_le_add (p _) (charge p _ _ _)
    obtain ⟨a,b,e,u,d⟩ := ih h.2 (x+c.n)
    exact ⟨solid c.m++w++a,b,by simp [e],by omega,by omega⟩

end Parse

end Tiles

end HP3D.Profile.Runs
