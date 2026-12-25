module

public import HP3D.StripArc

/-! Credit an arc either for restored bonds or for the links of a particular omitted H. Both endpoint sites remain available for the common donor set. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

theorem endpoints_paid {s : Set Cell} {x y : Cell} {D : Finset Site} {w : Gaps}
    {k u : ℕ} (h : Built w s x y k ∅ D u) : Built w s x y k {site x,site y} D u := by
  obtain ⟨C,f,_,a,b,c⟩ := h
  rw [empty_union] at f
  obtain ⟨v,g,p,r,m⟩ := f
  refine ⟨C,⟨v,g,p,r,?_⟩,by simp [disjoint_insert_right,a,b],a,b,c⟩
  intro t ht
  rcases mem_union.mp ht with e|e
  · simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact ⟨0,Nat.zero_le _,by cases w <;> rfl,congrArg _ g.start⟩
    exact ⟨_,le_rfl,finalH _,congrArg _ g.finish⟩
  exact m _ e

namespace Arc
variable {c : Arc} {w : Gaps} {n u : ℕ} {D : Finset Site}

def accepts (c : Arc) (s : ℕ) : Prop :=
  if s = 1 then c.direct else if s = 2 then c.q ≠ 0 else c.m ≠ 0

def first (c : Arc) (n : ℕ) := point (if n=0 then c.q else c.a)
def last (c : Arc) (n : ℕ) := point (if n=0 then c.q else c.b)

theorem Sound.span (v : c.Sound) (h : c.accepts (n+2)) :
    Span c.area (point c.x) (point c.y) (c.first n) (c.last n) n 123 := by
  cases n with
  | zero => simp [accepts] at h; exact v.one h
  | succ n =>
    simp [accepts] at h
    exact v.many h _ (Nat.succ_pos _)

theorem Sound.wire (v : c.Sound) {s : ℕ} (p : 0 < s) (h : c.accepts s) :
    Wire c.area (point c.x) (point c.y) s 125 := by
  match s with
  | 0 => omega
  | 1 =>
    have f := v.short h
    exact (Wire.edge f (step_ne f)).mono (Set.insert_subset c.ends.1
      (Set.singleton_subset_iff.mpr c.ends.2)) (by decide)
  | n+2 => exact (v.span h).wire

inductive Use (c : Arc) (D : Finset Site) : Gaps → ℕ → Prop
  | basic {w : Gaps} {u : ℕ} (p : 0 < w.length) (h : c.accepts (Lower.span w))
      (r : u ≤ due w) : Use c D w u
  | front {n u : ℕ} (h : c.accepts (n+2))
      (r : u ≤ links {site (c.first n)} D) : Use c D [0,n] u
  | back {n u : ℕ} (h : c.accepts (n+2))
      (r : u ≤ links {site (c.last n)} D) : Use c D [n,0] u

def borders (c : Arc) : Finset Site := {site (point c.x),site (point c.y)}

theorem Sound.build (v : c.Sound) (h : Use c D w u) (d : c.borders ⊆ D) :
    Built w c.area (point c.x) (point c.y) 125 c.borders D u := by
  apply endpoints_paid
  cases h with
  | basic p h r =>
    exact (restore (v.wire (p.trans_le (Sweep.span_le _)) h)).mono
      (Set.Subset.refl _) le_rfl (Subset.refl _) d r
  | front h r =>
    exact ((v.span h).paid D).mono (Set.Subset.refl _) le_rfl
      (Subset.refl _) (Subset.refl _) r
  | back h r =>
    exact ((v.span h).paidLast D).mono (Set.Subset.refl _) le_rfl
      (Subset.refl _) (Subset.refl _) r

end Arc
end Detour

end HP3D.Profile.Runs.Strip
