module

public import SquareHP.Contour

/-! Recover both ends of a unit seam and read its incident neighbors
    in the parameter interval of the walk that contributes the seam. -/
@[expose] public section
namespace SquareHP

theorem seam_ends {x y p q : Site} (a : Adj x y) (b : Adj p q) (e : seam x y = seam p q) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  have u := unit_cases a
  have v := unit_cases b
  simp only [seam,Prod.mk.injEq,decide_eq_decide] at e
  simp only [Prod.ext_iff]
  omega

namespace Seam

def Neighbor (v : ℕ → Site) (l h i : ℕ) (y : Site) :=
  (l < i ∧ y = v (i-1)) ∨ (i < h ∧ y = v (i+1))

theorem incident {v : ℕ → Site} {l h : ℕ} {x y : Site}
    (step : ∀ i, l ≤ i → i < h → Adj (v i) (v (i+1))) (a : Adj x y)
    (m : seam x y ∈ seams v l h) :
    ∃ i, l ≤ i ∧ i ≤ h ∧ x = v i ∧ Neighbor v l h i y := by
  obtain ⟨i,u,e⟩ := Finset.mem_image.mp m
  obtain ⟨b,c⟩ := Finset.mem_Ico.mp u
  rcases seam_ends a (step i b c) e.symm with ⟨r,s⟩|⟨r,s⟩
  · exact ⟨i,b,c.le,r,.inr ⟨c,s⟩⟩
  · exact ⟨i+1,by omega,c,r,.inl ⟨by omega,s⟩⟩

def Two (A : Site → Prop) := ∃ p q, ∀ y, A y → y = p ∨ y = q

theorem pair (v : ℕ → Site) (l h i : ℕ) : Two (Neighbor v l h i) :=
  ⟨v (i-1),v (i+1),by rintro y (⟨_,e⟩|⟨_,e⟩); exact .inl e; exact .inr e⟩

theorem endpoint (v : ℕ → Site) {l h i : ℕ} (e : i = l ∨ i = h) :
    ∃ p, ∀ y, Neighbor v l h i y → y = p := by
  rcases e with rfl|rfl
  · exact ⟨v (i+1),fun _ a => (a.resolve_left (fun u => (lt_irrefl _) u.1)).2⟩
  · exact ⟨v (i-1),fun _ a => (a.resolve_right (fun u => (lt_irrefl _) u.1)).2⟩

theorem Two.sub {A B : Site → Prop} (t : Two B) (s : ∀ y, A y → B y) : Two A := by
  obtain ⟨p,q,r⟩ := t
  exact ⟨p,q,fun y h => r y (s y h)⟩

theorem Two.only {A : Site → Prop} (t : Two A) {x : Site} (a : A x) :
    ∃ p, ∀ y, A y → y ≠ x → y = p := by
  obtain ⟨p,q,r⟩ := t
  rcases r x a with rfl|rfl
  · exact ⟨q,fun _ h n => (r _ h).resolve_left n⟩
  · exact ⟨p,fun _ h n => (r _ h).resolve_right n⟩

end Seam
end SquareHP
