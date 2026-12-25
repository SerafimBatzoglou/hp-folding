module

public import CubicHP.RaisedRun

/-! The r paired and r-1 cross contacts in the raised arms. Allow
an artificial first anchor, and count its replacement bend contact.
The same certificate covers genuine and covalent tip gaps. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

variable {n i j k z : ℕ} {u v : ℕ → ℕ} {f : Line} {H : ℕ → Prop}

/-- The first outgoing anchor may be P if we use the H at the next
step, at least three steps before the second anchor. -/
structure Marked (H : ℕ → Prop) (n : ℕ) (u : ℕ → ℕ) : Prop where
  rest : ∀ i, 0 < i → i ≤ n → H (u i)
  head : H (u 0) ∨ (0 < n ∧ u 0+4 ≤ u 1 ∧ H (u 0+1))

structure Links (f : Line) (H : ℕ → Prop) (n z : ℕ) (u v : ℕ → ℕ) : Prop where
  order : Ordered n u v
  early : ∀ i ≤ n, f (u i) = ray false false i z
  late : ∀ i ≤ n, f (v i) = ray true false i z
  marked : Marked H n u
  full : ∀ i ≤ n, H (v i)
  elbow : ¬H (u 0) → f (u 0+1) = ray false true 1 z

def edge (u v : ℕ → ℕ) (k : ℕ) : Edge := (u ((k+1)/2),v (k/2))

namespace Ordered
variable (q : Ordered n u v)
include q

theorem separated (l : i ≤ n) (r : j ≤ n) : u i < v j :=
  lt_of_le_of_lt (q.out.mono l le_rfl) (q.tip.trans_le (q.reverse r le_rfl))

theorem apart (l : k ≤ 2*n) (t : k = 2*n → u n+1 < v n) :
    u ((k+1)/2)+1 < v (k/2) := by
  by_cases e : k = 2*n
  · rw [show (k+1)/2 = n by omega,show k/2 = n by omega]
    exact t e
  have := q.decreasing (k/2) n (by omega) le_rfl
  have := q.separated (show (k+1)/2 ≤ n by omega) le_rfl
  omega

theorem edge_unique (l : i ≤ 2*n) (r : j ≤ 2*n) (e : edge u v i = edge u v j) :
    i = j := by
  simp only [edge,Prod.mk.injEq] at e
  have p : (i+1)/2 = (j+1)/2 := by
    rcases lt_trichotomy ((i+1)/2) ((j+1)/2) with a|a|a
    · exact False.elim ((q.out.strict _ _ a (by omega)).ne e.1)
    · exact a
    exact False.elim ((q.out.strict _ _ a (by omega)).ne e.1.symm)
  have x : i/2 = j/2 := by
    rcases lt_trichotomy (i/2) (j/2) with a|a|a
    · exact False.elim ((q.decreasing _ _ a (by omega)).ne e.2.symm)
    · exact a
    exact False.elim ((q.decreasing _ _ a (by omega)).ne e.2)
  omega

theorem links (m : Marked H n u) (h : ∀ i ≤ n, H (v i)) :
    Links (pair n u v) H n 1 u v := by
  refine ⟨q,fun _ l => q.early l,fun _ l => q.late l,m,h,fun bad => ?_⟩
  exact q.elbow (m.head.resolve_left bad).1

end Ordered

namespace Links
variable (w : Links f H n z u v)
include w

theorem regular (l : k ≤ 2*n) (p : H (u ((k+1)/2)))
    (t : k = 2*n → u n+1 < v n) : Hit f (v 0) H (edge u v k) := by
  have a : (k+1)/2 ≤ n := by omega
  have b : k/2 ≤ n := by omega
  refine ⟨w.order.reverse (Nat.zero_le _) b,w.order.apart l t,p,w.full _ b,?_⟩
  simp only [edge,w.early _ a,w.late _ b,ray,Adj,dirs]
  simp
  omega

theorem paid (l : k ≤ 2*n+1) (t : 2*n < k → u n+1 < v n) :
    Wins f (v 0) H k := by
  let S := (Finset.range k).image (edge u v)
  have size : S.card = k := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i a j b e
    simp only [Finset.coe_range,Set.mem_Iio] at a b
    exact w.order.edge_unique (by omega) (by omega) e
  have hit (i : ℕ) (a : i < k) (p : H (u ((i+1)/2))) :=
    w.regular (by omega : i ≤ 2*n) p (fun _ => t (by omega))
  by_cases e : H (u 0)
  · refine ⟨S,size.ge,?_⟩
    intro x u'
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp u'
    have b := Finset.mem_range.mp a
    apply hit i b
    by_cases g : (i+1)/2 = 0
    · rwa [g]
    exact w.marked.rest _ (by omega) (by omega)
  by_cases s : k = 0
  · rw [s]; exact Wins.zero _ _ _
  obtain ⟨m,g,h⟩ := w.marked.head.resolve_left e
  let alt : Edge := (u 0+1,u 1)
  have fresh : alt ∉ S := by
    intro a
    obtain ⟨i,b,r⟩ := Finset.mem_image.mp a
    have := Finset.mem_range.mp b
    exact (w.order.separated m (show i/2 ≤ n by omega)).ne (congrArg Prod.snd r.symm)
  have zero : edge u v 0 ∈ S :=
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
  refine ⟨insert alt (S.erase (edge u v 0)),?_,?_⟩
  · rw [Finset.card_insert_of_notMem (fun a => fresh (Finset.mem_of_mem_erase a)),
      Finset.card_erase_of_mem zero,size]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|y
  · refine ⟨(w.order.separated m (Nat.zero_le _)).le,show u 0+1+1 < u 1 by omega,
      h,w.marked.rest 1 (by decide) m,?_⟩
    change Adj (f (u 0+1)) (f (u 1))
    rw [w.elbow e,w.early _ m]
    exact cross _ _ _
  obtain ⟨ne,b⟩ := Finset.mem_erase.mp y
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp b
  have l := Finset.mem_range.mp a
  have : i ≠ 0 := fun e => ne (congrArg _ e)
  apply hit i l
  exact w.marked.rest _ (by omega) (by omega)

end Links
end CubicHP.Ratio.Single
