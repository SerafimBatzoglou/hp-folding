module

public import HP3D.TubeArm

/-! Find a crossing triple between the two increasing arms. Quantify the available length, including the exceptional one-bead case. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def backwards (l : List Block) := l.reverse.map Prod.swap

theorem backwards_cons (r : Block) (l : List Block) :
    backwards (r::l) = backwards l ++ [r.swap] := by simp [backwards]

theorem backwards_length (l : List Block) : (backwards l).length = l.length := by
  simp [backwards]

theorem gaps_backwards (l : List Block) : gaps (backwards l) = (gaps l).reverse := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [backwards_cons,gaps,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.reverse_append] at *
    simp [ih]

theorem Good.back {l : List Block} (h : Good l) : Good (backwards l) := by
  intro u hu
  obtain ⟨v,e,rfl⟩ := List.mem_map.mp hu
  exact (h v (List.mem_reverse.mp e)).symm

def Meet (u v : Level) (t : Block) :=
  u.y ≤ (v.add t.swap).y ∧ v.y ≤ (u.add t).y

theorem turning (u v : Level) (l : List Block) (ne : l ≠ [])
    (left : u.y ≤ (v.endAt (backwards l)).y) (right : v.y ≤ (u.endAt l).y) :
    ∃ p r q, l = p ++ r::q ∧ Meet (u.endAt p) (v.endAt (backwards q)) r := by
  induction l generalizing u with
  | nil => contradiction
  | cons r l ih =>
    rw [backwards_cons,Level.endAt,List.foldl_append,List.foldl_cons,List.foldl_nil] at left
    by_cases e : (v.endAt (backwards l)).y ≤ (u.add r).y
    · exact ⟨[],r,l,rfl,left,e⟩
    have h : l ≠ [] := by intro z; subst l; exact e right
    obtain ⟨p,s,q,t,w⟩ := ih (u.add r) h (le_of_not_ge e) right
    exact ⟨r::p,s,q,by rw [t,List.cons_append],w⟩

def Room (u v : Level) (n : ℕ) :=
  u.y ≤ v.y ∧
   (v.y-u.y+4 ≤ n ∨
    (v.y-u.y+3 = n ∧ u.y < v.y) ∨
    (v.y-u.y+2 = n ∧ u.y+2 ≤ v.y ∧ u.f = true))

theorem spare {u v : Level} {r : Block} (h : 0 < r.1 ∧ 0 < r.2)
    (a : u.y ≤ v.y) (b : v.y ≤ (u.add r).y) :
    Room u v (r.1+r.2+2) := by
  unfold Room
  simp only [Level.add,rise,shiftY] at b
  cases e : u.f <;> simp [e] at b ⊢ <;> omega

theorem Meet.room {u v : Level} {r : Block} (h : Meet u v r) (a : 0 < r.1 ∧ 0 < r.2) :
    Room u v (r.1+r.2+2) ∨ Room v u (r.1+r.2+2) := by
  rcases le_total u.y v.y with l|l
  · exact .inl (spare a l h.2)
  right
  rw [add_comm r.1 r.2]
  exact spare (r:=r.swap) a.symm l h.1

end Tube

end HP3D.Profile.Runs.Returns
