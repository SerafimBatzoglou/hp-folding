module

public import HP3D.StripInterfaces

/-! Consecutive paid chains with a prescribed first entry and an external successor. These interfaces let an insertion preserve both adjacent parts of the old chain. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library
open Train

def Segment (M i j : ℕ) (f : Flags) (w : ℕ) :=
  ∃ l : List Call, Good M l ∧ l≠[] ∧ Train.Fits l i ∧ Links l j ∧ word l=f ∧ w ≤ Train.total l

def Call.Ends (c : Call) (j : ℕ) :=
  c.panel.legal (entry j).panel c.exit ∧
  c.v ≤ c.panel.across (entry j).panel + c.panel.toll (entry j).panel c.exit

variable {M i j k w v : ℕ} {f t : Flags} {c : Call}

theorem Segment.one (s : c.Ends j) (a : c.amount ≤ M) :
    Segment M c.i j c.word c.amount := by
  refine ⟨[c],⟨by simpa using a,by simp⟩,by simp,by simp [Train.Fits],?_,by simp [word],
    by simp [Train.total]⟩
  intro a e d h
  simp only [List.getLast?_singleton,Option.mem_some_iff] at e
  subst a
  simpa only [Call.Next,Call.panel,h,Call.Ends] using s

theorem Segment.join (a : Segment M i j f w) (b : Segment M j k t v) :
    Segment M i k (f++t) (w+v) := by
  obtain ⟨l,g,n,x,y,rfl,h⟩ := a
  obtain ⟨u,e,m,p,q,rfl,s⟩ := b
  refine ⟨l++u,g.append e y p,by simp [n],x.append n,?_,word_append,?_⟩
  · rw [Links,List.getLast?_append_of_ne_nil _ m]
    exact q
  rw [total_append]
  omega

theorem Segment.less (a : Segment M i j f w) (h : v ≤ w) : Segment M i j f v := by
  obtain ⟨l,g,n,x,y,rfl,k⟩ := a
  exact ⟨l,g,n,x,y,rfl,h.trans k⟩

theorem Call.Ends.plain (a : c.panel.legal (entry j).panel c.exit)
    (h : c.v ≤ c.panel.across (entry j).panel+plainCost c.exit) : c.Ends j :=
  ⟨a,h.trans (Nat.add_le_add_left (le_max_left ..) _)⟩

theorem cap_forward (a b : ℕ) : forward a b ≤ 288 := by
  suffices ∀ l : List ℕ, (l.map fun d => countBits 48 (overlap a b d)).sum ≤ 48*l.length from
    (this offsets).trans (by decide)
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := (pop_limit 48 (overlap a b d)).1
    omega

theorem cap_meter (i : ℕ) : (entry i).panel.meter ≤ 897 := by
  have a := (bounds i).1
  simp only [Panel.ready,Bool.and_eq_true,decide_eq_true_eq] at a
  unfold Panel.meter touched
  have t := a.1.1.2
  have x := cap_forward (entry i).panel.E (entry i).panel.E
  have y := cap_forward (offset (entry i).panel.E) (barMask (entry i).panel.n)
  have z := cap_forward (barMask (entry i).panel.n) (offset (entry i).panel.E)
  omega

theorem cap_cross (a b : Panel) : a.across b ≤ 288 := cap_forward ..

end Detour.Library

end HP3D.Profile.Runs.Strip
