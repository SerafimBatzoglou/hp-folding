module

public import CubicHP.Twin

/-! Choose the closer gate end. In this direction the selected dimer
    is first, or it is second in a four-dimer data reading. -/
@[expose] public section
namespace CubicHP

variable {w : Word} {i j k : Idx w} {q : ℕ}

theorem Reading.bounds (h : Reading i q j) :
    j.val ≤ i.val+(4+5*q) ∧ i.val ≤ j.val+(4+5*q) := by
  induction h with
  | arrive b _ _ =>
    have := b.indices
    omega
  | dimer b a _ _ ih =>
    have := b.indices
    unfold Along at a
    omega

/-- In the chosen order k is the first H of the selected dimer.
    The offset from i accounts for all letters up to that H. -/
def Early (i j : Idx w) (q : ℕ) (k : Idx w) :=
  (j.val = i.val+(4+5*q) ∧ (k.val = i.val+4 ∨ (q = 4 ∧ k.val = i.val+9))) ∨
  (i.val = j.val+(4+5*q) ∧ (i.val = k.val+4 ∨ (q = 4 ∧ i.val = k.val+9)))

theorem Early.near (h : Early i j q k) :
    i.val ≤ k.val+9 ∧ k.val ≤ i.val+9 := by unfold Early at h; omega

namespace Spell
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)} {x y : Site}

/-- The directions are kept correlated with the chosen gate occurrence. -/
def Directed (e : Event g m ss) (i j : Idx (word g m ss)) :=
  (i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left)

theorem Directed.program {e : Event g m ss} {i j : Idx (word g m ss)}
    (a : Directed e i j) : Tip i ∧ Reading i e.q j := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e.read.1,e.read.2.2.1⟩
  · exact ⟨e.read.2.1,e.read.2.2.2⟩

theorem Directed.black {e : Event g m ss} {i j : Idx (word g m ss)}
    (a : Directed e i j) (h : Roles B ss) (q : e.q = 4) : i.val % 2 = black ss := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (e.four_black h q).1
  · exact (e.four_black h q).2

theorem early_forward (h : Roles B ss) {u v : Idx (word g m ss)}
    (a : Terminal u) (b : Terminal v) (eq : u.val+1 = v.val) :
    ∃ e : Event g m ss, ∃ i j k, Directed e i j ∧ Early i j e.q k ∧ (k = u ∨ k = v) := by
  obtain ⟨z,eu,p⟩ := twin_of_bond (syntax_word ..) a b eq
  obtain ⟨e,d,lt,ez⟩ := locate_twin p
  have left : e.left.val = e.base+3 := rfl
  have right := e.right_eq
  have r := e.range h
  by_cases side : 2*d < e.q
  · exact ⟨e,e.left,e.right,u,.inl ⟨rfl,rfl⟩,.inl ⟨right,by omega⟩,.inl rfl⟩
  · exact ⟨e,e.right,e.left,v,.inr ⟨rfl,rfl⟩,.inr ⟨right,by omega⟩,.inr rfl⟩

theorem early (h : Roles B ss) (p : f.Paired x y) :
    ∃ e : Event g m ss, ∃ i j k, Directed e i j ∧ Early i j e.q k ∧
      (f.pos k = x ∨ f.pos k = y) := by
  obtain ⟨u,v,a,b,eq,rfl,rfl⟩ := p
  have result : ∃ e : Event g m ss, ∃ i j k,
      Directed e i j ∧ Early i j e.q k ∧ (k = u ∨ k = v) := by
    rcases eq with d|d
    · exact early_forward h a b d
    · obtain ⟨e,i,j,k,r,s,c⟩ := early_forward h b a d
      exact ⟨e,i,j,k,r,s,c.symm⟩
  obtain ⟨e,i,j,k,r,s,c⟩ := result
  exact ⟨e,i,j,k,r,s,c.imp (congrArg f.pos) (congrArg f.pos)⟩

end Spell
end CubicHP
