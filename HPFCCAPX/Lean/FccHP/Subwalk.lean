module

public import FccHP.Marks

/-! Track the occupied sites, H sites and HP bonds of subwalks
through concatenation and reversal. -/
@[expose] public section
namespace FccHP.Fold
variable {u v w : Word} {a b c d : Site} {f : Fold u} {g : Fold v} {h : Fold w}

def occupied (f : Fold u) := Finset.univ.image f.pos

@[simp] theorem mem_occupied {x : Site} :
    x ∈ f.occupied ↔ ∃ i, f.pos i = x := by simp [occupied]

theorem black_subset_occupied (f : Fold u) : f.black ⊆ f.occupied :=
  Finset.image_mono f.pos (Finset.subset_univ _)

theorem marked_occupied {x y : Site} (m : y ∈ f.marks x) : y ∈ f.occupied := by
  obtain ⟨_,_,j,_,rfl⟩ := f.mem_marks.mp m
  exact mem_occupied.mpr ⟨j,rfl⟩

def Pins (f : Fold u) (a b : Site) :=
  0 < u.length ∧ (∀ i, i.val = 0 → f.pos i = a) ∧ (∀ i, i.val+1 = u.length → f.pos i = b)

structure Subwalk (f : Fold u) (g : Fold v) : Prop where
  sites : f.occupied ⊆ g.occupied
  black : f.black ⊆ g.black
  marks : ∀ x, f.marks x ⊆ g.marks x

theorem Subwalk.trans (p : f.Subwalk g) (q : g.Subwalk h) : f.Subwalk h :=
  ⟨p.sites.trans q.sites,p.black.trans q.black,fun x => (p.marks x).trans (q.marks x)⟩

theorem subwalk_of_map (τ : Idx u → Idx v) (same : ∀ i, g.pos (τ i) = f.pos i)
    (read : ∀ i, v.get (τ i) = u.get i)
    (along : ∀ i j, Along i j → Along (τ i) (τ j)) : f.Subwalk g := by
  constructor
  · intro x m
    obtain ⟨i,rfl⟩ := mem_occupied.mp m
    exact mem_occupied.mpr ⟨_,same i⟩
  · intro x m
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨_,mem_hs.mpr ((read i).trans (mem_hs.mp h)),same i⟩
  · intro x y m
    obtain ⟨i,rfl,j,p,rfl⟩ := f.mem_marks.mp m
    obtain ⟨s,t⟩ := mem_alt.mp p
    exact g.mem_marks.mpr ⟨_,same i,_,mem_alt.mpr ⟨along i j s,by rw [read,read]; exact t⟩,same j⟩

end FccHP.Fold
