module

public import CubicHP.TorusFacts
public import CubicHP.Streams

/-! Identifiers for the glued graph. Each gadget keeps its
    interior sites and shares the six rim positions by matching element. -/
@[expose] public section
namespace CubicHP.Patch

abbrev Port (n : ℕ) := Fin 3 × Fin n × Fin 2
abbrev Obj (p n d : ℕ) := (Fin p × Fin d) ⊕ Port n
def count (p n d : ℕ) := p*d + 3*(n*2)

abbrev System (p n : ℕ) := Fin p → Fin 3 → Fin n

variable {p n d : ℕ}

def number : Obj p n d ≃ Fin (count p n d) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finSumFinEquiv

def part (x : Fin 6) : Fin 3 := ⟨x.val/2,by omega⟩
def bit (x : Fin 6) : Fin 2 := ⟨x.val%2,by omega⟩
def slot (h : Fin 3) (j : Fin 2) : Fin 6 := ⟨2*h.val+j.val,by omega⟩
theorem slot_part (h : Fin 3) (j : Fin 2) : part (slot h j) = h := by decide +revert
theorem slot_bit (h : Fin 3) (j : Fin 2) : bit (slot h j) = j := by decide +revert
theorem slot_id (a : Fin 6) : slot (part a) (bit a) = a := by decide +revert

variable (S : System p n)
def port (t : Fin p) (a : Fin 6) : Port n := (part a,S t (part a),bit a)

def place (d : ℕ) (t : Fin p) (i : Fin (d+6)) : Obj p n d :=
  if h : i.val < d then .inl (t,⟨i.val,h⟩)
  else .inr (port S t ⟨i.val-d,by omega⟩)

def inner (i : Fin d) : Fin (d+6) := ⟨i.val,by omega⟩
def outer (d : ℕ) (a : Fin 6) : Fin (d+6) := ⟨d+a.val,by omega⟩

theorem place_in (t : Fin p) (i : Fin d) : place S d t (inner i) = .inl (t,i) := by
  simp [place,inner,i.isLt]

theorem place_out (t : Fin p) (a : Fin 6) : place S d t (outer d a) = .inr (port S t a) := by
  simp [place,outer]

theorem cases_pos (i : Fin (d+6)) : (∃ a, i = inner a) ∨ ∃ a, i = outer d a := by
  by_cases k : i.val < d
  · exact .inl ⟨⟨i.val,k⟩,rfl⟩
  · exact .inr ⟨⟨i.val-d,by omega⟩,Fin.ext (by simp only [outer]; omega)⟩

theorem port_eq {t u : Fin p} {a b : Fin 6} (eq : port S t a = port S u b) :
    a = b ∧ S t (part a) = S u (part b) := by
  simp only [port,Prod.mk.injEq] at eq
  exact ⟨(slot_id a).symm.trans ((congrArg₂ slot eq.1 eq.2.2).trans (slot_id b)),eq.2.1⟩

theorem place_eq {t u : Fin p} {i j : Fin (d+6)}
    (eq : place S d t i = place S d u j) :
    i = j ∧ (i.val < d → t = u) := by
  rcases cases_pos i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases cases_pos j with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    simp only [place_in,place_out,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at eq
  · exact ⟨congrArg inner eq.2,fun _ => eq.1⟩
  · exact ⟨congrArg _ (port_eq S eq).1,by simp [outer]⟩

end CubicHP.Patch
