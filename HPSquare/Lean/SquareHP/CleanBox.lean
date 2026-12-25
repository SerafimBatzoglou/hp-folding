module

public import SquareHP.ScanBudget

/-! Four clean lines enclose a rectangle of sites with no contour edge
    passing in or out. Their coordinates index faces, not vertices. -/
@[expose] public section
namespace SquareHP
open Flux

def Box.Trim (D : Box) (k : ℤ) (x : Site) :=
  D.x0+k ≤ x.1 ∧ x.1 < D.x1-k ∧ D.y0+k ≤ x.2 ∧ x.2 < D.y1-k

namespace Scan
variable {F : Site → ℤ} {E : Finset Seam} {D : Box} {d : ℤ}

def pane (A : Box) (x : Site) := A.x0 < x.1 ∧ x.1 ≤ A.x1 ∧ A.y0 < x.2 ∧ x.2 ≤ A.y1

theorem pane_stable (A : Box)
    (hor : ∀ y, A.y0 < y → y ≤ A.y1 → ∀ x, x = A.x0 ∨ x = A.x1 → (false,x,y) ∉ E)
    (ver : ∀ x, A.x0 < x → x ≤ A.x1 → ∀ y, y = A.y0 ∨ y = A.y1 → (true,x,y) ∉ E) :
    Seam.Stable E (pane A) := by
  have ew (x y : ℤ) (m : (false,x,y) ∈ E) : pane A (x,y) ↔ pane A (x+1,y) := by
    have a (p : A.y0 < y) (q : y ≤ A.y1) : x ≠ A.x0 ∧ x ≠ A.x1 :=
      ⟨fun e => hor _ p q _ (.inl e) m,fun e => hor _ p q _ (.inr e) m⟩
    simp only [pane]
    by_cases r : A.y0 < y ∧ y ≤ A.y1
    · have := a r.1 r.2
      omega
    · omega
  have ns (x y : ℤ) (m : (true,x,y) ∈ E) : pane A (x,y) ↔ pane A (x,y+1) := by
    have a (p : A.x0 < x) (q : x ≤ A.x1) : y ≠ A.y0 ∧ y ≠ A.y1 :=
      ⟨fun e => ver _ p q _ (.inl e) m,fun e => ver _ p q _ (.inr e) m⟩
    simp only [pane]
    by_cases r : A.x0 < x ∧ x ≤ A.x1
    · have := a r.1 r.2
      omega
    · omega
  rintro ⟨x,y⟩ ⟨u,v⟩ e m
  have z := unit_cases e
  simp only at z
  rcases z with ⟨rfl,rfl⟩|⟨a,rfl⟩|⟨rfl,rfl⟩|⟨rfl,b⟩
  · exact ew x v (by simpa [seam] using m)
  · have p : x = u+1 := by omega
    rw [p,seam_swap] at m
    rw [p]
    exact (ew u v (by simpa [seam] using m)).symm
  · exact ns u y (by simpa [seam] using m)
  · have p : y = v+1 := by omega
    rw [p,seam_swap] at m
    rw [p]
    exact (ns u v (by simpa [seam] using m)).symm

namespace Good
variable {b : Bool} {i : ℤ} (h : Good F E D d b i)
include h

theorem avoids {t : ℤ} (a : lo D (!b)+d ≤ t) (c : t ≤ hi D (!b)-d) :
    (b,point b i t) ∉ E := by
  obtain ⟨u,v,_,p,q,_,_,eq,_⟩ := h
  rw [← edge_iff,eq,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem full {t : ℤ} (a : lo D (!b)+d ≤ t) (c : t < hi D (!b)-d) :
    F (point b i t) ≠ 0 := by
  obtain ⟨u,v,_,p,q,_,_,_,filled,_⟩ := h
  exact (filled t).mpr ⟨by omega,by omega⟩

theorem interval {t r k : ℤ} (a : F (point b i t) ≠ 0) (c : F (point b i r) ≠ 0)
    (l : t ≤ k) (u : k ≤ r) : F (point b i k) ≠ 0 := by
  obtain ⟨x,y,_,_,_,_,_,_,filled,_⟩ := h
  have := (filled t).mp a
  have := (filled r).mp c
  exact (filled k).mpr ⟨by omega,by omega⟩

end Good

theorem Budget.pane_at (B : Budget F E D d) {p : Site} (inner : D.Trim (2*d) p) :
    ∃ A : Box, pane A p ∧ Seam.Stable E (pane A) ∧
      D.y0+d ≤ A.y0 ∧ F (A.x1,p.2) ≠ 0 ∧ Good F E D d false A.x1 := by
  have := B.pos
  unfold Box.Trim at inner
  obtain ⟨l,u,v,left⟩ := B.find false (p.1-d) (by change D.x0 ≤ _; omega)
    (by change _ ≤ D.x1; omega)
  obtain ⟨r,x,y,right⟩ := B.find false (p.1+1) (by change D.x0 ≤ _; omega)
    (by change _ ≤ D.x1; omega)
  obtain ⟨a,o,q,bot⟩ := B.find true (p.2-d) (by change D.y0 ≤ _; omega)
    (by change _ ≤ D.y1; omega)
  obtain ⟨b,s,t,top⟩ := B.find true (p.2+1) (by change D.y0 ≤ _; omega)
    (by change _ ≤ D.y1; omega)
  refine ⟨⟨l,r,a,b⟩,by unfold pane; simp only; omega,?_,by simp only; omega,
    right.full (t := p.2) (by change D.y0+d ≤ _; omega) (by change _ < D.y1-d; omega),right⟩
  apply pane_stable
  all_goals simp only
  · rintro k e g i (rfl|rfl)
    · exact left.avoids (t := k) (by change D.y0+d ≤ _; omega) (by change _ ≤ D.y1-d; omega)
    · exact right.avoids (t := k) (by change D.y0+d ≤ _; omega) (by change _ ≤ D.y1-d; omega)
  · rintro i e g k (rfl|rfl)
    · exact bot.avoids (t := i) (by change D.x0+d ≤ _; omega) (by change _ ≤ D.x1-d; omega)
    · exact top.avoids (t := i) (by change D.x0+d ≤ _; omega) (by change _ ≤ D.x1-d; omega)

end Scan
end SquareHP
