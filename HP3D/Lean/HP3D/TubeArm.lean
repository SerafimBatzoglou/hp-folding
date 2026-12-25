module

public import HP3D.TubeVolume

/-! Iterate paid triples along one arm. An alternating clean-level invariant makes consecutive boxes disjoint except at the shared H. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

abbrev Block := ℕ × ℕ

def Good (l : List Block) := ∀ r ∈ l, 0 < r.1 ∧ 0 < r.2
def gaps (l : List Block) := l.flatMap fun r => [r.1,r.2]

structure Level where
  y : ℤ
  f : Bool

namespace Level

def atX (u : Level) (x : ℤ) := base x u.y u.f
def add (u : Level) (r : Block) : Level := ⟨u.y + rise u.f r.1 r.2,!u.f⟩
def endAt (u : Level) (l : List Block) := l.foldl add u

theorem grows (u : Level) {r : Block} (h : 0 < r.1) : u.y < (u.add r).y :=
  lt_add_of_pos_right _ (rise_pos _ h)

theorem up (u : Level) {l : List Block} (h : Good l) : u.y ≤ (u.endAt l).y := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons r l ih =>
    exact (u.grows (h r List.mem_cons_self).1).le.trans
      (ih _ (fun _ a => h _ (List.mem_cons_of_mem _ a)))

end Level

def band (x : ℤ) (u v : Level) : Set Cell := {p |
  p 0 = x ∧ -2 ≤ p 2 ∧ p 2 ≤ 0 ∧ u.y ≤ p 1 ∧ p 1 ≤ v.y ∧
    (u.f = true → p 1 = u.y → p = u.atX x) ∧
    (v.f = false → p 1 = v.y → p = v.atX x)}

theorem touching {x : ℤ} {u v w : Level} {p : Cell} (a : p ∈ band x u v)
    (b : p ∈ band x v w) : p = v.atX x := by
  have e := le_antisymm a.2.2.2.2.1 b.2.2.2.1
  cases h : v.f
  · exact a.2.2.2.2.2.2 h e
  exact b.2.2.2.2.2.1 h e

theorem band_union (x : ℤ) {u v w : Level} (l : u.y < v.y) (r : v.y < w.y) :
    band x u v ∪ band x v w ⊆ band x u w := by
  rintro p (⟨a,b,c,d,e,f,_⟩|⟨a,b,c,d,e,_,g⟩)
  · exact ⟨a,b,c,d,e.trans r.le,f,fun _ _ => by omega⟩
  exact ⟨a,b,c,l.le.trans d,e,fun _ _ => by omega,g⟩

theorem one (x : ℤ) (u : Level) {r : Block} (h : 0 < r.1 ∧ 0 < r.2) :
    Earned [r.1,r.2] (band x u (u.add r)) (u.atX x) ((u.add r).atX x) 10 1 := by
  simpa only [band,Level.add,Level.atX,Bool.not_eq_false',box,tip] using
    triple_paid x u.y u.f h.1 h.2

theorem alone (x : ℤ) (u : Level) :
    Earned [] (band x u u) (u.atX x) (u.atX x) 0 0 := by
  have a : u.atX x ∈ band x u u := by
    cases h : u.f <;> simp [band,Level.atX,base,h,railZ]
  refine ⟨∅,endpoints [] ?_ |>.mono (Set.Subset.refl _) le_rfl (empty_subset _),Nat.zero_le _⟩
  change Wire _ _ _ 0 0
  exact ⟨_,Trace.zero a,fun i _ j _ _ => by omega,steps_any ..⟩

theorem arm (x : ℤ) (u : Level) {l : List Block} (h : Good l) :
    Earned (gaps l) (band x u (u.endAt l)) (u.atX x) ((u.endAt l).atX x)
      (10*l.length) l.length := by
  induction l generalizing u with
  | nil => exact alone _ _
  | cons r l ih =>
    have d := h r List.mem_cons_self
    have e : Good l := fun _ a => h _ (List.mem_cons_of_mem _ a)
    by_cases z : l = []
    · subst l; exact one x u d
    have s : (u.add r).y < ((u.add r).endAt l).y := by
      cases l with
      | nil => contradiction
      | cons a l =>
        exact ((u.add r).grows (e a List.mem_cons_self).1).trans_le
          (Level.up _ (fun _ b => e _ (List.mem_cons_of_mem _ b)))
    obtain ⟨B,t,p⟩ := (one x u d).append (ih _ e) (fun _ => touching)
    rw [List.length_cons,Nat.add_comm l.length 1,mul_add,mul_one]
    exact ⟨_,t.mono (band_union _ (u.grows d.1) s) le_rfl (Subset.refl _),p⟩

end Tube

end HP3D.Profile.Runs.Returns
