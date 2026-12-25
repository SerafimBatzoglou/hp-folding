module

public import CubicHP.Track

/-! Unscored pieces in a bounded reserved set. Existence of a walk
suffices. A shortest one is simple and has a uniform turn bound. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def Reach (s : Set Cell) (x y : Cell) := ∃ n v, Trace s x y n v
def Wire (s : Set Cell) (x y : Cell) (n b : ℕ) :=
  ∃ v, Trace s x y n v ∧ Simple v n ∧ Short b (steps v n)

variable {x y z : Cell} {s t : Set Cell} {n m k l : ℕ} {v : Track}

theorem Wire.aligned (w : Wire s x y n k) : Aligned x y n := by
  obtain ⟨p,t,_,_⟩ := w
  rw [← t.start,← t.finish]
  exact aligned_track p t.step _ le_rfl

theorem Trace.zero (h : x ∈ s) : Trace s x x 0 (fun _ => x) :=
  ⟨rfl,rfl,fun _ _ => h,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem Reach.refl (h : x ∈ s) : Reach s x x := ⟨_,_,Trace.zero h⟩

theorem Reach.one (h : Step x y) (a : x ∈ s) (b : y ∈ s) : Reach s x y := by
  refine ⟨1,fun i => if i = 0 then x else y,rfl,rfl,?_,?_⟩
  · intro i _
    split <;> assumption
  intro i hi
  have : i = 0 := by omega
  subst i
  exact h

theorem Reach.symm (a : Reach s x y) : Reach s y x := by
  obtain ⟨_,_,h⟩ := a
  exact ⟨_,_,h.reverse⟩

theorem Reach.mono (a : Reach s x y) (sub : s ⊆ t) : Reach t x y := by
  obtain ⟨_,_,h⟩ := a
  exact ⟨_,_,h.mono sub⟩

theorem Reach.trans (a : Reach s x y) (b : Reach s y z) : Reach s x z := by
  obtain ⟨_,_,p⟩ := a
  obtain ⟨_,_,q⟩ := b
  exact ⟨_,_,(p.append q).mono (Set.union_subset (Set.Subset.rfl) (Set.Subset.rfl))⟩

theorem Trace.shorten (a : Trace s x y n v) {i j : ℕ} (ij : i < j) (hj : j ≤ n)
    (e : v i = v j) : ∃ m < n, ∃ w, Trace s x y m w := by
  have p : Trace s x (v i) i v :=
    ⟨a.start,rfl,fun l hl => a.inside l (by omega),fun l hl => a.step l (by omega)⟩
  have q : Trace s (v i) y (n-j) (fun l => v (j+l)) := by
    refine ⟨e.symm,?_,fun l hl => a.inside _ (by omega),fun l hl => a.step _ (by omega)⟩
    rw [Nat.add_sub_of_le hj,a.finish]
  exact ⟨_,by omega,_,(p.append q).mono (Set.union_subset (Set.Subset.rfl) (Set.Subset.rfl))⟩

theorem Reach.simple (a : Reach s x y) : ∃ n v, Trace s x y n v ∧ Simple v n := by
  classical
  obtain ⟨v,h⟩ := Nat.find_spec a
  refine ⟨_,v,h,fun i hi j hj e => ?_⟩
  rcases lt_trichotomy i j with l|l|l
  · obtain ⟨m,t,g⟩ := h.shorten l hj e
    exact False.elim (Nat.find_min a t g)
  · exact l
  obtain ⟨m,t,g⟩ := h.shorten l hi e.symm
  exact False.elim (Nat.find_min a t g)

theorem Simple.card (h : Simple v n) (D : Finset Cell) (sub : ∀ i ≤ n, v i ∈ D) :
    n + 1 ≤ D.card := by
  let f : Fin (n+1) → D := fun i => ⟨v i.val, sub i.val (Nat.le_of_lt_succ i.isLt)⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (h i.val (by omega) j.val (by omega) (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective f inj

theorem Reach.wire (a : Reach s x y) (D : Finset Cell) (sub : s ⊆ D) :
    ∃ n ≤ D.card, Wire s x y n D.card := by
  obtain ⟨n,v,t,p⟩ := a.simple
  have b := p.card D (fun i hi => sub (t.inside i hi))
  exact ⟨n,by omega,v,t,p,(steps_any v n).mono (by omega)⟩

theorem Wire.mono (h : Wire s x y n k) (sub : s ⊆ t) (le : k ≤ l) :
    Wire t x y n l := by
  obtain ⟨v,a,b,c⟩ := h
  exact ⟨v,a.mono sub,b,c.mono le⟩

theorem Wire.append (h : Wire s x y n k) (g : Wire t y z m l)
    (unique : ∀ d ∈ s, d ∈ t → d = y) : Wire (s ∪ t) x z (n+m) (k+l) := by
  obtain ⟨v,a,b,c⟩ := h
  obtain ⟨w,e,f,j⟩ := g
  refine ⟨_,a.append e,b.append a e f unique,?_⟩
  rw [steps_paste (a.finish.trans e.start.symm)]
  exact c.append j

end CubicHP.Ratio.Grid
