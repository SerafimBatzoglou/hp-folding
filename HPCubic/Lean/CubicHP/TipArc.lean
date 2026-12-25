module

public import CubicHP.TipTime

/-! Vertical excursions. Use the elastic clock scheduler for lengths.
The geometry here is local to turns, with either sign of vertical ray. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave
open Elastic (Arc)

structure Tube where
  root : Site
  sign : ℤ

def Tube.has (b : Tube) (p : Site) :=
  X p = X b.root ∧ Y p = Y b.root ∧
  (0 ≤ b.sign → Z b.root ≤ Z p) ∧ (b.sign ≤ 0 → Z p ≤ Z b.root)

def apart (a b : Tube) : Bool :=
  X a.root ≠ X b.root || Y a.root ≠ Y b.root ||
  (a.sign ≤ 0 && 0 ≤ b.sign && Z a.root < Z b.root) ||
  (b.sign ≤ 0 && 0 ≤ a.sign && Z b.root < Z a.root)

theorem Tube.ne {a b : Tube} {p q : Site} (s : apart a b) (l : a.has p) (r : b.has q) :
    p ≠ q := by
  rintro rfl
  simp only [apart,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
  unfold has at l r
  omega

def splitTubes (xs ys : List Tube) := xs.all fun a => ys.all (apart a)

theorem separate {xs ys : List Tube} {p q : Site} (s : splitTubes xs ys)
    (l : ∃ a ∈ xs, a.has p) (r : ∃ b ∈ ys, b.has q) : p ≠ q := by
  obtain ⟨a,ha,u⟩ := l
  obtain ⟨b,hb,v⟩ := r
  exact Tube.ne (List.all_eq_true.mp (List.all_eq_true.mp s a ha) b hb) u v

def dot (p : Site) : Tube := ⟨p,0⟩
theorem at_dot (p : Site) : (dot p).has p := ⟨rfl,rfl,fun _ => le_rfl,fun _ => le_rfl⟩

def shiftZ (up : Bool) (p : Site) (j : ℕ) : Site :=
  (X p,Y p,if up then Z p+j else Z p-j)

def positive (e : Arc) := decide (e.kind = .up)
def tubes (e : Arc) : List Tube :=
  let up := positive e
  let s : ℤ := if up then 1 else -1
  if e.kind = .fixed then [dot e.p]
  else [⟨e.p,s⟩,⟨shiftZ up e.q 1,s⟩]

def arc (e : Arc) (h j : ℕ) :=
  if j ≤ h then shiftZ (positive e) e.p j else shiftZ (positive e) e.q (2*h+1-j)

def checkArc (e : Arc) : Bool :=
  decide (Adj e.p e.q) && (e.kind = .fixed || X e.p ≠ X e.q || Y e.p ≠ Y e.q)

variable {h i j : ℕ} {p q : Site} {e : Arc}

@[simp] theorem shift_zero (u : Bool) (p : Site) : shiftZ u p 0 = p := by
  simp [shiftZ,X,Y,Z]

theorem shift_adj (u : Bool) (i : ℕ) (a : Adj p q) :
    Adj (shiftZ u p i) (shiftZ u q i) := by
  have eq : shiftZ u q i - shiftZ u p i = q-p := by
    cases u <;> ext <;> simp [shiftZ,X,Y,Z]
  unfold Adj
  rwa [eq]

theorem shift_next (u : Bool) (p : Site) (i : ℕ) :
    Adj (shiftZ u p i) (shiftZ u p (i+1)) := by
  cases u <;> simp [shiftZ,Adj,dirs,Prod.mk_sub_mk]

@[simp] theorem start_arc (e : Arc) (h : ℕ) : arc e h 0 = e.p := by simp [arc]

theorem end_arc (e : Arc) (h : ℕ) : arc e h (2*h+1) = e.q := by simp [arc]; omega

theorem arc_covered (fix : e.kind = .fixed → h = 0) (b : j < 2*h+1) :
    ∃ a ∈ tubes e, a.has (arc e h j) := by
  by_cases f : e.kind = .fixed
  · have : j = 0 := by have := fix f; omega
    rw [this,start_arc]
    exact ⟨dot e.p,by simp [tubes,f],at_dot _⟩
  by_cases t : j ≤ h
  · refine ⟨⟨e.p,if positive e then 1 else -1⟩,by simp [tubes,f],?_⟩
    cases c : positive e <;> simp [Tube.has,arc,t,c,shiftZ,X,Y,Z]
  refine ⟨⟨shiftZ (positive e) e.q 1,if positive e then 1 else -1⟩,by simp [tubes,f],?_⟩
  cases c : positive e <;> simp [Tube.has,arc,t,c,shiftZ,X,Y,Z] <;> omega

theorem arc_run (ok : checkArc e) (fix : e.kind = .fixed → h = 0) :
    Weave.Run (arc e h) (2*h+1) := by
  simp only [checkArc,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro i l j r eq
    have a : h = 0 ∨ X e.p ≠ X e.q ∨ Y e.p ≠ Y e.q :=
      ok.2.elim (fun c => c.elim (fun f => .inl (fix f)) (fun z => .inr (.inl z)))
        (fun z => .inr (.inr z))
    have b : X e.p ≠ X e.q ∨ Y e.p ≠ Y e.q ∨ Z e.p ≠ Z e.q := by
      by_contra! eq
      have r : e.p = e.q := Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)
      exact dir_ne_neg ok.1 (by rw [r,sub_self,neg_zero])
    unfold arc at eq
    split_ifs at eq <;> cases c : positive e <;> simp [shiftZ,c] at eq <;> omega
  intro i hi
  unfold arc
  split_ifs with a b
  · exact shift_next _ _ _
  · rw [show 2*h+1-(i+1) = i by omega]
    exact shift_adj _ _ ok.1
  · omega
  rw [show 2*h+1-i = 2*h+1-(i+1)+1 by omega]
  exact adj_symm (shift_next _ _ _)

end CubicHP.Ratio.Double.Tip
