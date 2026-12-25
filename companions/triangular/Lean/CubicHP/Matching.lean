module

public import CubicHP.Damage

/-! All gadgets carrying the complete V class form a matching.
    One representative AC edge per first-part element suffices for loss. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def Matching (M : Finset (Fin p)) := ∀ h, Set.InjOn (fun t => S t h) ↑M

def token (n : ℕ) (p : ℕ) (x : Fin n) : Fin (count p n 27) :=
  number (.inr (0,x,0))

theorem edge_token (t : Fin p) (x : Fin n) (i : Fin 33)
    (e : edge S t i = token n p x) : 27 ≤ i.val ∧ S t 0 = x := by
  have a : place S 27 t i = .inr (0,x,0) := number.injective e
  rcases cases_pos (d := 27) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [place_in] at a
    contradiction
  · rw [place_out,Sum.inr.injEq,port,Prod.mk.injEq,Prod.mk.injEq] at a
    exact ⟨by simp [outer],a.1 ▸ a.2.1⟩

variable {S} {C : Covered S} {P : Pack p n}

theorem matching (h : (graph C).Packing P) : Matching S (selected S P) := by
  intro d t mt u mu eq
  let i := rim (slot d 0)
  have same : edge S t i = edge S u i := (rim_iff S).mpr (by rw [slot_part]; exact eq)
  have e : V S t i = V S u i :=
    h.ac ((Finset.mem_filter.mp mt).2 i) ((Finset.mem_filter.mp mu).2 i) same
  exact (face_unique (active i) e).1

theorem covered_token (h : (graph C).Packing P) (x : Fin n)
    (hit : token n p x ∈ P.image (ref .ac)) :
    x ∈ (selected S P ∪ damaged C P).image (fun t => S t 0) := by
  obtain ⟨a,m,e⟩ := Finset.mem_image.mp hit
  obtain ⟨t,i,⟨hi,rfl⟩|rfl⟩ := orientation h m
  · exact False.elim (not_lt_of_ge (edge_token S t x i e).1 hi)
  · refine Finset.mem_image.mpr ⟨t,Finset.mem_union.mpr ?_,(edge_token S t x i e).2⟩
    by_cases bad : t ∈ damaged C P
    · exact .inr bad
    · exact .inl (intact_V h (intact bad) m)

end CubicHP.Patch
