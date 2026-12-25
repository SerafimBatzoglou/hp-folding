module

public import HP3D.ProjectionTests

/-! Combine the two ends of every arc into one bitmap for each attribute. The same six-word is allowed to occur at either end. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

def combine (x y : ℕ) := (x % 2^size) ||| (y <<< size)

theorem first (x y : ℕ) {i : ℕ} (h : i < size) :
    (combine x y).testBit i = x.testBit i := by
  simp only [combine,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    decide_eq_true h,decide_eq_false (not_le.mpr h),Bool.true_and,Bool.false_and,Bool.or_false]

theorem second (x y i : ℕ) : (combine x y).testBit (size+i) = y.testBit i := by
  have h : size+i ≥ size := Nat.le_add_right ..
  simp only [combine,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    decide_eq_true h,decide_eq_false (not_lt.mpr h),Bool.true_and,Bool.false_and,Bool.false_or,
    Nat.add_sub_cancel_left]

def bothEnds (j : ℕ) : Plane :=
  let x := planes j
  let y := planes (j+1)
  ⟨combine x.pos y.pos,combine x.lng y.lng,combine x.fl y.fl,combine x.fr y.fr,
    combine x.bl y.bl,combine x.br y.br⟩

theorem at_tail (e : History.Edge) (j : Fin 6) :
    Models (chooseRow e) (bothEnds j.val) (Scan.read (e.val.1 j.castSucc)) := by
  have h := (encodes e).2 j.castSucc
  have t := (encodes e).1
  constructor <;> simp only [bothEnds,first _ _ t]
  exact h.pos
  exact h.lng
  exact h.fl
  exact h.fr
  exact h.bl
  exact h.br

theorem at_head (e : History.Edge) (j : Fin 6) :
    Models (size+chooseRow e) (bothEnds j.val) (Scan.read (e.val.1 j.succ)) := by
  have h := (encodes e).2 j.succ
  constructor <;> simp only [bothEnds,second]
  exact h.pos
  exact h.lng
  exact h.fl
  exact h.fr
  exact h.bl
  exact h.br

abbrev Vertex := Fin 10 → Bool
def tail (a : Arc) : Vertex := fun j => feature (800+j.val) a
def head (a : Arc) : Vertex := fun j => feature (810+j.val) a
def code (j : Fin 10) := combine (expand (800+j.val)) (expand (810+j.val))

theorem tail_eq (e : History.Edge) (j : Fin 10) :
    (code j).testBit (chooseRow e) = tail (image e) j :=
  (first _ _ (encodes e).1).trans (act (encodes e).1 _)

theorem head_eq (e : History.Edge) (j : Fin 10) :
    (code j).testBit (size + chooseRow e) = head (image e) j :=
  (second ..).trans (act (encodes e).1 _)

def constantOn (m x : ℕ) := ((m &&& x) == 0) || ((m &&& x) == m)

theorem same {m x i j : ℕ} (v : constantOn m x) (a : m.testBit i) (b : m.testBit j) :
    x.testBit i = x.testBit j := by
  have f (p : ℕ) (d : m.testBit p) : x.testBit p = (m &&& x).testBit p := by
    rw [Nat.testBit_and,d,Bool.true_and]
  rw [f i a,f j b]
  simp only [constantOn,Bool.or_eq_true,beq_iff_eq] at v
  rcases v with v|v
  · simp [v]
  rw [v,a,b]

def fixed : ℕ → ℕ → ℕ → List Symbol → Bool
  | 0,_,m,_ => (List.finRange 10).all fun c => constantOn m (code c)
  | n+1,j,m,l => l.all fun t =>
    fixed n (j+1) (choose m (bothEnds j) (Scan.read t)) (Batch.next t)

theorem equal {n j m i k : ℕ} {l : List Symbol} (h : fixed n j m l)
    (p : ℕ → Symbol) (fst : 0 < n → p 0 ∈ l) (reg : ∀ q, q+1 < n → arc (p q) (p (q+1)))
    (a : m.testBit i) (b : m.testBit k)
    (u : ∀ q < n, Models i (bothEnds (j+q)) (Scan.read (p q)))
    (v : ∀ q < n, Models k (bothEnds (j+q)) (Scan.read (p q)))
    (c : Fin 10) : (code c).testBit i = (code c).testBit k := by
  induction n generalizing j m l p with
  | zero => exact same (List.all_eq_true.mp h c (List.mem_finRange _)) a b
  | succ n ih =>
    rw [fixed,List.all_eq_true] at h
    have t := h _ (fst (by omega))
    apply ih t (fun q => p (q+1)) _ _ ((chosen ..).mpr ⟨a,u 0 (by omega)⟩)
      ((chosen ..).mpr ⟨b,v 0 (by omega)⟩)
    · intro q r
      rw [show j+1+q = j+(q+1) by omega]
      exact u _ (by omega)
    · intro q r
      rw [show j+1+q = j+(q+1) by omega]
      exact v _ (by omega)
    · intro w
      exact List.mem_filter.mpr ⟨List.mem_finRange _,reg 0 (by omega)⟩
    intro q z
    exact reg (q+1) (by omega)

end Quotient

end Batch
end Local
end
end HP3D.Profile
