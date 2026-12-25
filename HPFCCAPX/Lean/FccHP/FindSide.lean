module

public import FccHP.ArithmeticAddress

/-! Search the intervals of one group of strands for a returned
site. Self-avoidance and interval separation give uniqueness. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}
variable {A : EdgeGroup bits g p} {u v : Fin g × Fin p} {f : Fold w} {Z : Site}

def grid (g p : ℕ) : List (Fin g × Fin p) :=
  (List.finRange g).flatMap (fun i => List.ofFn (fun j => (i,j)))

theorem mem_grid (u : Fin g × Fin p) : u ∈ grid g p :=
  List.mem_flatMap.mpr ⟨u.1,List.mem_finRange _,List.mem_ofFn.mpr ⟨u.2,rfl⟩⟩

def EdgeGroup.contains (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ)
    (t : Tag (period bits)) (points : ℕ → Site) (Z : Site) (u : Fin g × Fin p) : Bool :=
  let xs := packet pos (A u.1 u.2)
  ((seven bits pos).ports t (A.startAt pos o d u) xs).any
    (fun v => decide (points v.2 = Z))

def EdgeGroup.find (A : EdgeGroup bits g p) (pos : 0 < bits) (o d : ℕ)
    (t : Tag (period bits)) (points : ℕ → Site) (Z : Site) : Option (Fin g × Fin p) :=
  (grid g p).find? (A.contains pos o d t points Z)

namespace Placed
variable (h : Placed pos w o e d A) {tag : Tag (period bits)}
include h

theorem contains_site (mem : A.contains pos o d tag f.coord Z u = true) :
    ∃ i : Idx w, A.address pos o d u ≤ i.val ∧
      i.val < A.address pos o d u + (A.piece pos u).length ∧ f.pos i = Z := by
  simp only [EdgeGroup.contains,EdgeGroup.startAt_eq,List.any_eq_true,decide_eq_true_eq] at mem
  obtain ⟨v,inList,eq⟩ := mem
  obtain ⟨x,_,lo,hi,mid,b,leg,tip⟩ := (h.enclosed u).ports.mp inList
  have port : (seven bits pos).Port x tag b.start.val := ⟨_,leg,rfl⟩
  have bound := (h.enclosed u).port_bound lo hi mid port
  rw [← tip,Fold.coord_val] at eq
  exact ⟨_,bound.1,bound.2,eq⟩

theorem find_unique (mem : A.contains pos o d tag f.coord Z u = true) :
    A.find pos o d tag f.coord Z = some u := by
  unfold EdgeGroup.find
  cases found : (grid g p).find? (A.contains pos o d tag f.coord Z) with
  | none => exact (List.find?_eq_none.mp found _ (mem_grid u) mem).elim
  | some v =>
    obtain ⟨x,l,r,a⟩ := h.contains_site mem
    obtain ⟨y,l',r',b⟩ := h.contains_site (List.find?_some found)
    have eq := f.unique (a.trans b.symm)
    subst y
    by_cases same : v = u
    · rw [same]
    rcases h.sep v u same with before | before <;> omega

theorem find_tip (row : A.rows pos w o d u s x)
    (tip : f.TipAt (seven bits pos) x tag Z) :
    A.find pos o d tag f.coord Z = some u := by
  obtain ⟨b,leg,eq⟩ := tip
  apply h.find_unique
  simp only [EdgeGroup.contains,EdgeGroup.startAt_eq,List.any_eq_true,decide_eq_true_eq]
  refine ⟨(x.val,b.start.val),(h.enclosed u).ports.mpr ?_,(f.coord_val _).trans eq⟩
  exact ⟨x,rfl,row.1,row.2.1,row.2.2.1,b,leg,rfl⟩

end Placed
end FccHP.Seven
