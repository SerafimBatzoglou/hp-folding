module

public import HP3D.SixTotals

/-! Reversing a row preserves the number of streaks. The two short outer strings together cost at most two requests. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

variable {p q a : Gaps} {s : List ℕ} {l : Line}

theorem ShortRuns.rev (h : ShortRuns s) : ShortRuns s.reverse :=
  fun _ e => h _ (List.mem_reverse.mp e)

theorem ShortRuns.flip (h : ShortRuns s) :
    requests true s.reverse = requests true s := by
  rw [h.rev.value,h.value,List.length_reverse,List.sum_reverse]

theorem chop {m : ℕ} (h : 3 ≤ m) (a b : List ℕ) :
    requests true (a++m::b) = requests true a + requests true b := by
  rw [separated (r:=m::b) (fun _ => (reset h _ _).trans (reset h _ _).symm),reset h]

theorem flip_aux (r : List ℕ) (d : ∀ m ∈ r, 0 < m) (u : ShortRuns s) :
    requests true (s++r).reverse = requests true (s++r) := by
  induction r generalizing s with
  | nil => simpa using u.flip
  | cons m r ih =>
    have v := d m List.mem_cons_self
    have e : ∀ n ∈ r, 0 < n := fun n a => d _ (List.mem_cons_of_mem _ a)
    by_cases h : 3 ≤ m
    · have t := ih (s:=[]) e (by simp [ShortRuns])
      rw [List.nil_append] at t
      rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        chop h,chop h,t,u.flip,add_comm]
    rw [← List.singleton_append (x:=m) (l:=r),← List.append_assoc]
    apply ih e
    intro n f
    rcases List.mem_append.mp f with g|g
    · exact u n g
    obtain rfl := List.mem_singleton.mp g
    omega

theorem oriented (b : Bool) (w : Gaps) :
    requests true (sizes 1 (orient b w)) = requests true (sizes 1 w) ∧
    positives (orient b w) = positives w ∧ (orient b w).length = w.length := by
  cases b
  · exact ⟨rfl,rfl,rfl⟩
  simp only [orient,ite_true,reverse,List.length_reverse,and_true]
  constructor
  · exact flip_aux (s:=[]) _ (all_pos _ _ (by decide)) (by simp [ShortRuns])
  have := size_count w.reverse 1
  rw [reverse,List.length_reverse,size_count] at this
  omega

theorem ShortRuns.trailing (h : ShortRuns s) (a : List ℕ) (b : Bool) :
    requests b (a++s) ≤ requests b a + 1 := by
  induction a generalizing b with
  | nil =>
    rw [List.nil_append,h.value,requests]
    split <;> omega
  | cons m a ih =>
    rw [List.cons_append,requests,requests]
    have := ih (nextBit b m)
    omega

theorem Part.stats (h : Part a p l q) :
    requests true (sizes 1 a) ≤ gross countHH l + 2 ∧
    positives a + 1 = l.chunks.length + gross countRun l + positives p + positives q := by
  obtain ⟨rfl,g,e,t⟩ := h
  constructor
  · obtain ⟨s,u,b⟩ := g.list
    rw [List.append_assoc,b]
    rcases t with rfl|⟨k,t,rfl,d,y⟩
    · rw [List.append_nil,separated (fun _ => (e.streak _).trans (e.streak _).symm),
        u.value,e.streak]
      split <;> omega
    rw [split d,← List.append_assoc]
    have f := y.trailing (s++sizes 1 l.word) true
    rw [separated (fun _ => (e.streak _).trans (e.streak _).symm),u.value,e.streak] at f
    split at f <;> omega
  rw [positives_add,positives_add]
  have := e.count
  omega

end Parse

end Tiles

end HP3D.Profile.Runs
