module

public import SquareHP.CleanBox

/-! Axis-aligned paths of unit faces, with integer endpoints. -/
@[expose] public section
namespace SquareHP

def Between (x y t : ℤ) := min x y ≤ t ∧ t ≤ max x y

def FaceArea (o : Site) (r : ℤ) (x : Site) :=
  o.1-r ≤ x.1 ∧ x.1 < o.1+r ∧ o.2-r ≤ x.2 ∧ x.2 < o.2+r

theorem FaceArea.box {o x y z : Site} {r : ℤ} (p : FaceArea o r x) (q : FaceArea o r y)
    (a : Between x.1 y.1 z.1) (b : Between x.2 y.2 z.2) : FaceArea o r z := by
  unfold FaceArea at *
  unfold Between at *
  omega

namespace Reach
variable {U : Site → Prop}

theorem segment (g : ℤ → Site) (step : ∀ i, Adj (g i) (g (i+1))) {a b : ℤ}
    (mem : ∀ i, Between a b i → U (g i)) : Reach U (g a) (g b) := by
  have inc (x y : ℤ) (le : x ≤ y) (h : ∀ i, x ≤ i → i ≤ y → U (g i)) :
      Reach U (g x) (g y) := by
    have aux (n : ℕ) (bound : x+n ≤ y) : Reach U (g x) (g (x+n)) := by
      induction n with
      | zero => simpa using Reach.here (h x le_rfl le)
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact (ih (by omega)).step (step _) (h _ (by omega) (by omega))
    have := aux (y-x).toNat (by omega)
    rwa [show x+↑(y-x).toNat = y by omega] at this
  rcases le_total a b with le|le
  · exact inc a b le (fun i _ _ => mem i (by unfold Between; omega))
  · exact (inc b a le (fun i _ _ => mem i (by unfold Between; omega))).symm

theorem row {a b i : ℤ} (mem : ∀ x, Between a b x → U (x,i)) :
    Reach U (a,i) (b,i) :=
  segment (fun t => (t,i)) (fun _ => by simp [Adj,dirs,Prod.mk_sub_mk]) mem

theorem col {a b i : ℤ} (mem : ∀ y, Between a b y → U (i,y)) :
    Reach U (i,a) (i,b) :=
  segment (fun t => (i,t)) (fun _ => by simp [Adj,dirs,Prod.mk_sub_mk]) mem

theorem rectangle {p q : Site}
    (m : ∀ x, Between p.1 q.1 x.1 → Between p.2 q.2 x.2 → U x) : Reach U p q := by
  have a : Reach U p (q.1,p.2) :=
    row (fun i u => m (i,p.2) u (by unfold Between; simp))
  exact a.trans (col (fun i u => m (q.1,i) (by unfold Between; simp) u))

end Reach

namespace Scan.Good
variable {F : Site → ℤ} {E : Finset Seam} {D : Box} {d : ℤ} {o p q : Site} {r : ℤ}

theorem span {b : Bool} {i t u k : ℤ} (g : Good F E D d b i)
    (a : F (point b i t) ≠ 0) (c : F (point b i u) ≠ 0) (h : Between t u k) :
    F (point b i k) ≠ 0 := by
  unfold Between at h
  rcases le_total t u with l|l
  · exact g.interval a c (by omega) (by omega)
  · exact g.interval c a (by omega) (by omega)

theorem connect (x : Good F E D d false q.1) (y : Good F E D d true q.2)
    (u : F p ≠ 0) (v : F q ≠ 0) (a : FaceArea o r p) (b : FaceArea o r q)
    (eq : p.1 = q.1 ∨ p.2 = q.2) :
    Reach (fun z => F z ≠ 0 ∧ FaceArea o r z) p q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  simp only at x y eq
  rcases eq with rfl|rfl
  · apply Reach.col
    intro n h
    exact ⟨x.span (t := j) (u := l) u v h,a.box b (by simp [Between]) h⟩
  · apply Reach.row
    intro n h
    exact ⟨y.span (t := i) (u := k) u v h,a.box b h (by simp [Between])⟩

end Scan.Good
end SquareHP
