module

public import SquareHP.ReadRemoval

/-! Evaluate the exact horizontal intervals without enumerating their points. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Strip
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem span_bounds (B : Inventory ℕ) (p : ℕ → ℕ → Site) (v : ℕ → Site) (i : ℕ) :
    let j := B.len i - 1
    let s := B.span p v i
    s.lo = (if (v i).1 = 1 then (p i 0).1-B.rad i 0 else (p i j).1-B.rad i j) ∧
    s.hi = (if (v i).1 = 1 then (p i j).1+B.rad i j else (p i 0).1+B.rad i 0) := by
  by_cases h : (v i).1 = 1 <;>
    simp only [Inventory.len,Inventory.span,Inventory.rad,Inventory.track,
    Track.span,Track.part,Track.rad,tokenSpan,coverSpan,segment,h,↓reduceIte] <;>
    split_ifs <;> exact ⟨rfl,rfl⟩

theorem hit_iff (s t : Section) (a : ℤ) :
    s.Hit t a ↔ max s.lo (t.lo+a) < min s.hi (t.hi-a) := by
  rw [Section.Hit,Finset.not_disjoint_iff]
  simp only [Section.Trim,Finset.mem_Ico]
  constructor
  · rintro ⟨i,⟨b,c⟩,d,e⟩
    exact lt_of_le_of_lt (max_le b d) (lt_min c e)
  intro l
  exact ⟨_,⟨le_max_left _ _,lt_of_lt_of_le l (min_le_left _ _)⟩,
    le_max_right _ _,lt_of_lt_of_le l (min_le_right _ _)⟩

def Scene.ofInventory (B : Inventory ℕ) (p : ℕ → ℕ → Site) (v : ℕ → Site) (e : ℤ) : Scene :=
  ⟨B.len,B.rad,p,v,B.Q,B.Z,e⟩

variable {B : U → Inventory ℕ} {p : U → ℕ → ℕ → Site} {v : U → ℕ → Site}
  {e : U → ℤ} {i j : U → ℕ}

theorem Observed.endpoints (d : Observed k x (fun u => Scene.ofInventory (B u) (p u) (v u) (e u)))
    (a : Count k x i) :
    Signed k x (fun u => ((B u).span (p u) (v u) (i u)).lo) ∧
    Signed k x (fun u => ((B u).span (p u) (v u) (i u)).hi) := by
  have b := (d.len a).pred
  have z := Count.const k x 0
  have c := (d.centers a z).left
  have t := (d.centers a b).left
  have s := (d.axes a).left.eq (Signed.const k x 1)
  exact ⟨(Signed.choose s (c.sub (d.rad a z)) (t.sub (d.rad a b))).congr
    (fun u => (span_bounds (B u) (p u) (v u) (i u)).1.symm),
    (Signed.choose s (t.add (d.rad a b)) (c.add (d.rad a z))).congr
    (fun u => (span_bounds (B u) (p u) (v u) (i u)).2.symm)⟩

theorem Observed.hit (d : Observed k x (fun u => Scene.ofInventory (B u) (p u) (v u) (e u)))
    (t : Signed k x (fun u => (B u).a)) (a : Count k x i) (b : Count k x j) :
    Fast k x (fun u => [decide (((B u).span (p u) (v u) (i u)).Hit
      ((B u).span (p u) (v u) (j u)) (B u).a)]) := by
  obtain ⟨l,r⟩ := d.endpoints a
  obtain ⟨c,h⟩ := d.endpoints b
  exact iffT (ltZ (maxZ l (c.add t)) (minZ r (h.sub t))) (fun _ => (hit_iff _ _ _).symm)

end SquareHP.Binary.IO
