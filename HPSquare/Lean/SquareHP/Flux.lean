module

public import SquareHP.Model

/-! Integer crossing numbers of paths. These statements use only unit steps.
    They apply to paths in an arbitrary allowed set of lattice sites. -/

@[expose] public section
namespace SquareHP

theorem unit_cases {x y : Site} (a : Adj x y) :
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨
    (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := by
  simp only [Adj, dirs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_sub, Prod.snd_sub] at a
  omega

inductive Reach (U : Site → Prop) (start : Site) : Site → Prop
  | here (h : U start) : Reach U start start
  | step {x y} (path : Reach U start x) (a : Adj x y) (h : U y) : Reach U start y

namespace Reach
variable {U : Site → Prop} {x y z : Site}

theorem last (p : Reach U x y) : U y := by
  cases p with
  | here h => exact h
  | step _ _ h => exact h

theorem trans (p : Reach U x y) (q : Reach U y z) : Reach U x z := by
  induction q with
  | here => exact p
  | step _ a h ih => exact ih.step a h

theorem symm (p : Reach U x y) : Reach U y x := by
  induction p with
  | here h => exact .here h
  | step path a h ih => exact ((Reach.here h).step (adj_symm a) path.last).trans ih

theorem const {α : Type} (p : Reach U x y) (F : Site → α)
    (h : ∀ a b, U a → U b → Adj a b → F a = F b) : F x = F y := by
  induction p with
  | here => rfl
  | step path a hy ih => exact ih.trans (h _ _ path.last hy a)

end Reach

namespace Flux

def east (z : Site) : Site := (z.1+1,z.2)
def north (z : Site) : Site := (z.1,z.2+1)

/-- Endpoint contribution for a ray crossing the row above z. -/
def ray (z a : Site) : ℤ := if z.1 < a.1 ∧ a.2 = z.2+1 then 1 else 0

/-- Signed crossing of the right-going ray just above z, by the edge a to b. -/
def edge (a b z : Site) : ℤ :=
  if z.1 < a.1 then
    (if z.2 < b.2 then 1 else 0) - (if z.2 < a.2 then 1 else 0)
  else 0

theorem edge_east {a b : Site} (h : Adj a b) (z : Site)
    (ha : east z ≠ a) (hb : east z ≠ b) : edge a b z = edge a b (east z) := by
  simp only [east, ne_eq, Prod.ext_iff] at ha hb
  have u := unit_cases h
  unfold edge east
  simp only
  split_ifs <;> omega

theorem edge_north {a b : Site} (h : Adj a b) (z : Site)
    (ha : north z ≠ a) (hb : north z ≠ b) :
    edge a b z - edge a b (north z) = ray z b - ray z a := by
  simp only [north, ne_eq, Prod.ext_iff] at ha hb
  have u := unit_cases h
  have t : (z.1 < a.1 ∧ b.2 = z.2 + 1) ↔ (z.1 < b.1 ∧ b.2 = z.2 + 1) := by omega
  unfold edge north ray
  simp only [← t]
  split_ifs <;> omega

/-- Endpoint form of the discrete crossing law. -/
structure Laws (U : Site → Prop) (a b : Site) (F : Site → ℤ) : Prop where
  horizontal : ∀ z, ¬ U (east z) → F z = F (east z)
  vertical : ∀ z, ¬ U (north z) → F z - F (north z) = ray z b - ray z a

theorem exists_field {U : Site → Prop} {a b : Site} (p : Reach U a b) :
    ∃ F, Laws U a b F := by
  induction p with
  | here =>
    exact ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => by simp⟩
  | @step x y path adj hy ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨fun z => F z + edge x y z, ?_, ?_⟩
    · intro z hz
      rw [hF.horizontal z hz,
          edge_east adj z (fun e => hz (e.symm ▸ path.last)) (fun e => hz (e.symm ▸ hy))]
    · intro z hz
      have hx := hF.vertical z hz
      have he := edge_north adj z (fun e => hz (e.symm ▸ path.last)) (fun e => hz (e.symm ▸ hy))
      omega

theorem along {V : Site → Prop} {F : Site → ℤ}
    (h : ∀ z, V z → V (east z) → F z = F (east z))
    (v : ∀ z, V z → V (north z) → F z = F (north z)) :
    ∀ a b, V a → V b → Adj a b → F a = F b := by
  intro a b ha hb adj
  rcases unit_cases adj with e|e|e|e
  · have : b = east a := Prod.ext e.1 e.2
    subst b
    exact h a ha hb
  · have : a = east b := by ext <;> simp only [east] <;> omega
    subst a
    exact (h b hb ha).symm
  · have : b = north a := Prod.ext e.1 e.2
    subst b
    exact v a ha hb
  · have : a = north b := by ext <;> simp only [north] <;> omega
    subst a
    exact (v b hb ha).symm

end Flux
end SquareHP
