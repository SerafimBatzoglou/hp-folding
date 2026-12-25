module

public import HP3D.DepthOverlap

/-! A row of neighboring columns pays the sum of their local values, up to an end cost independent of the row length. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Posts

def occupy (x z : ℤ) : List Post → Finset Site
  | [] => ∅
  | p::l => p.sites x z ∪ occupy (x+1) z l

def cap (k : ℕ) : Post := ⟨0,k-1⟩

def value (k : ℕ) : List Post → ℤ
  | [] => 0
  | p::l => p.worth (l.headD (cap k)) + value k l

def Valid (k : ℕ) (l : List Post) :=
  ∀ p ∈ l, p.lo < p.hi ∧ k-1 ≤ p.hi ∧ p.hi ≤ k+1

variable {k : ℕ} {p : Post} {l r : List Post} {x z : ℤ}

theorem Valid.tail (h : Valid k (p::l)) : Valid k l :=
  fun u a => h u (List.mem_cons_of_mem _ a)

theorem Valid.head (h : Valid k l) : k-1 ≤ (l.headD (cap k)).hi := by
  cases l with
  | nil => exact le_rfl
  | cons p l => exact (h _ List.mem_cons_self).2.1

theorem append (h : Valid k r) (l : List Post) :
    value k l + value k r ≤ value k (l++r) := by
  induction l with
  | nil => simp [value]
  | cons p l ih =>
    rw [List.cons_append,value,value,add_assoc]
    exact add_le_add (by
      cases l with
      | nil => exact p.mono _ _ (Nat.zero_le _) h.head
      | cons _ _ => exact le_rfl) ih

theorem bounds {a : Site} (e : a ∈ occupy x z l) : x ≤ cell a 0 ∧ cell a 2=z := by
  induction l generalizing x with
  | nil => simp [occupy] at e
  | cons p l ih =>
    rcases mem_union.mp e with g|g
    · exact ⟨(Post.loc g).1.ge,(Post.loc g).2.1⟩
    obtain ⟨a,b⟩ := ih g
    exact ⟨by omega,b⟩

theorem split (p : Post) (l : List Post) (x z : ℤ) :
    volume (occupy x z (p::l)) = volume (p.sites x z)+volume (occupy (x+1) z l)+
      2*links (p.sites x z) (occupy (x+1) z l) := by
  apply volume_union
  apply disjoint_left.mpr
  intro b h g
  have := (Post.loc h).1
  have := (bounds g).1
  omega

theorem account (h : Valid k l) (x z : ℤ) :
    2*(value k l + 2*((l.headD (cap k)).lo:ℤ)) ≤
    (volume (occupy x z l):ℤ) + 4*(k+1:ℤ) := by
  induction l generalizing x with
  | nil => simp [value,cap]; omega
  | cons p l ih =>
    obtain ⟨a,_,b⟩ := h p List.mem_cons_self
    rw [value,List.headD_cons,split]
    cases l with
    | nil =>
      have y : 2*(p.mass-1) ≤ volume (p.sites x z) := inside ..
      have u : p.worth (cap k) ≤ 3*(p.mass:ℤ)-2 := by unfold Post.worth; omega
      simp only [value,List.headD_nil]
      unfold Post.mass at *
      omega
    | cons q l =>
      have f := p.lower q a x z
      have g := ih h.tail (x+1)
      have y : links (p.sites x z) (q.sites (x+1) z) ≤
          links (p.sites x z) (occupy (x+1) z (q::l)) :=
        links_mono (Subset.refl _) subset_union_left
      simp only [List.headD_cons] at g ⊢
      omega

end Posts

end HP3D.Profile.Runs.Depth
