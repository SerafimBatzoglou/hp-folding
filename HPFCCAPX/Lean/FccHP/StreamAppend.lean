module

public import FccHP.StreamCopy

/-! Append the two framing bits to the buffer before relocation. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def framed (f : ℕ → ℕ) (n i : ℕ) : ℕ := if i < n then f i else if i = n then 0 else 1

theorem frame_eq (w : Data) (h : ∀ i < w.length, f i = cell w i)
    (v : i < (Finish.frame w).length) :
    framed f w.length i = cell (Finish.frame w) i := by
  rw [Finish.length] at v
  simp only [framed,Finish.frame,Finish.tail,List.append_assoc,List.cons_append,List.nil_append]
  split
  · rename_i l
    rw [h i l,cell,cell,List.getElem?_append_left l]
  rename_i t
  rw [cell,List.getElem?_append_right (by omega)]
  split
  · rename_i e; subst i; simp
  rw [show i-w.length = 1 by omega]; rfl

def append := Program.seq (.assignInd (.add (.reg 7) (.reg 6)) (.const 0))
  (.seq (.assignInd (.add (.add (.reg 7) (.reg 6)) (.const 1)) (.const 1))
    (.assign 6 (.add (.reg 6) (.const 2))))

theorem appended (lo : 100 ≤ r) (hi : r+(n+2) ≤ B) (src : σ 7 = r) (len : σ 6 = n)
    (read : ∀ j < n, σ (r+j) = f j) :
    ProgramBoundedIn B σ append ∧ (append.eval σ) 7 = r ∧ (append.eval σ) 6 = n+2 ∧
    ∀ j < n+2, (append.eval σ) (r+j) = framed f n j := by
  have h6 : 6 < r+n := by omega
  have h7 : 7 < r+n := by omega
  simp only [append,ProgramBoundedIn,ExprBoundedIn,eval_seq,eval_assignInd,eval_assign,
    Expr.eval,writeReg,src,len,ite_eq_right h6.ne,ite_eq_right h7.ne,
    ite_eq_right (show 6 ≠ r+n+1 by omega),ite_eq_right (show 7 ≠ r+n+1 by omega)]
  refine ⟨by omega,by split <;> omega,by simp,?_⟩
  intro j h
  unfold framed
  by_cases a : j < n
  · rw [ite_eq_left a,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),read j a]
  split_ifs <;> omega

theorem finished (lo : 100 ≤ r) (hi : r+(n+2) ≤ B) (src : σ 7 = r) (len : σ 6 = n)
    (read : ∀ j < n, σ (r+j) = f j) :
    ProgramBoundedIn B σ (append.seq move) ∧ Published (n+2) (framed f n) ((append.seq move).eval σ) := by
  have g := appended lo hi src len read
  have p := copied lo hi g.2.1 g.2.2.1 g.2.2.2
  exact ⟨⟨g.1,p.1⟩,by rw [eval_seq]; exact p.2⟩

end FccHP.Stream
