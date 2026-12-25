module

public import HP3D.ScanPrices
public import Mathlib.Data.Fintype.Pi

/-! The full history graph before any quotient: six symbols of
overlap, one symbol of advance and a bit remembering the last
completed nonempty zero run. -/
@[expose] public section
namespace HP3D.Profile.History
open Scan

abbrev State := (Fin 6 → Symbol) × Bool
abbrev Frame := Fin 7 → Symbol
abbrev Edge := {p : Frame × Bool // ∀ i : Fin 6, arc (p.1 i.castSucc) (p.1 i.succ) = true}

def pos (e : Edge) (k : Fin 7) : Bool := decide ((Scan.read (e.val.1 k)).kind ≠ 0)

def begins (e : Edge) := !pos e 5 && pos e 6
def singleton (e : Edge) := pos e 4 && begins e
def streak (e : Edge) := e.val.2 && singleton e

def memory (a : Gaps) : ℕ → Bool
  | 0 => false
  | i+1 => if start a i then !prev a (i-1) else memory a i

def window (a : Gaps) (i : ℕ) : Edge :=
  ⟨(fun j => path a (i+j.val+1),memory a (i+6)),fun j => by
    simp only [Fin.val_castSucc,Fin.val_succ,← add_assoc]
    exact path_arc a _⟩

theorem symbol (a : Gaps) (i : ℕ) (j : Fin 7) :
    Scan.read ((window a i).val.1 j) = mark a (i+j.val) := read_step ..

theorem positive_at (a : Gaps) (i : ℕ) (j : Fin 7) :
    pos (window a i) j = positive a (i+j.val) := by
  rw [pos,symbol]
  apply Bool.eq_iff_iff.mpr
  simp only [mark,positive,cap,ne_eq,Fin.ext_iff,Fin.val_zero,decide_eq_true_eq]
  omega

theorem start_at (a : Gaps) (i : ℕ) : begins (window a i) = start a (i+6) := by
  rw [begins,positive_at,positive_at,start,prev]
  rfl

def update (e : Edge) := if begins e then !pos e 4 else e.val.2

theorem update_at (a : Gaps) (i : ℕ) : update (window a i) = memory a (i+1+6) := by
  rw [update,start_at,positive_at,show i+1+6 = i+6+1 by omega,memory,
    show i+6-1 = i+4+1 by omega,prev]
  rfl

def graph : Walk Edge State where
  tail e := (fun j => e.val.1 j.castSucc,e.val.2)
  head e := (fun j => e.val.1 j.succ,update e)
  read := window
  next a i := by
    apply Prod.ext
    · funext j
      simp only [window,Fin.val_castSucc,Fin.val_succ]
      rw [show i+1+j.val = i+(j.val+1) by omega]
    exact (update_at a i).symm

variable (L : Limit)

theorem law : Circulation graph (graph.flow L) := graph.law L

noncomputable def freq (f : Edge → Bool) := ∑ e, graph.flow L e * if f e then 1 else 0

theorem represents (f : Edge → Bool) :
    L.rate (fun a i => f (window a i)) = freq L f := graph.event L f

theorem reads (f : Test) (g : Edge → Bool) (k : ℕ)
    (e : ∀ a i, g (window a i) = f a (i+k)) : L.rate f = freq L g := by
  rw [← represents,← L.shift f k]
  exact congrArg L.rate (funext fun a => funext fun i => (e a i).symm)

def endF (e : Edge) := Joint.paidF (Scan.read (e.val.1 6))
def endB (e : Edge) := Joint.paidB (Scan.read (e.val.1 6))
def endLong (e : Edge) := decide ((Scan.read (e.val.1 6)).kind = 2)

theorem common :
    L.rate positive = freq L (fun e => pos e 6) ∧
    L.rate start = freq L begins ∧ L.rate long = freq L endLong ∧
    L.rate matched = freq L endF ∧ L.rate matched = freq L endB ∧
    L.rate missed = freq L (fun e => endLong e && !endF e) := by
  refine ⟨reads L _ _ 6 (fun a i => positive_at a i 6),reads L _ _ 6 start_at,?_,?_,?_,?_⟩
  · apply reads L _ _ 6
    intro a i
    rw [endLong,symbol]; simp only [mark,Joint.cap_two]; rfl
  · apply reads L _ _ 6
    intro a i
    rw [endF,symbol]; simp only [Joint.paidF,mark,Joint.cap_two]; rfl
  · rw [Joint.same L]
    apply reads L _ _ 6
    intro a i
    rw [endB,symbol]; simp only [Joint.paidB,mark,Joint.cap_two]; rfl
  apply reads L _ _ 6
  intro a i
  simp only [endLong,endF,symbol,Joint.paidF,mark,Joint.cap_two,missed,miss,used]
  change _ = (decide (2 ≤ gap a (i+(6 : Fin 7).val)) &&
    !(Scan.left a (i+(6 : Fin 7).val) || Scan.left a (i+(6 : Fin 7).val+1)))
  generalize decide (2 ≤ gap a (i+(6 : Fin 7).val)) = b
  cases b <;> simp

end HP3D.Profile.History
