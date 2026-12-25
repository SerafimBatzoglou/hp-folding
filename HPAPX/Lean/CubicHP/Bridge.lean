module

public import CubicHP.Face

/-! Ordinary joins and the set of exceptional H sites. The predicate on
    bridges refers only to the word and works in either reading direction. -/
@[expose] public section
namespace CubicHP
open Letter

variable {w : Word} {i p q r j : Idx w}

structure Bridge (i p q r j : Idx w) : Prop where
  start : i ∈ hs w
  stop : j ∈ hs w
  pP : w.get p = P
  qP : w.get q = P
  rP : w.get r = P
  ip : Along i p
  pq : Along p q
  qr : Along q r
  rj : Along r j
  distinct : p ≠ r

def Regular (i : Idx w) :=
  ∀ p, Along i p → w.get p = P → ∃ q r j, Bridge i p q r j

theorem Bridge.rev (b : Bridge i p q r j) : Bridge j r q p i :=
  ⟨b.stop,b.start,b.rP,b.qP,b.pP,along_symm b.rj,along_symm b.qr,
    along_symm b.pq,along_symm b.ip,b.distinct.symm⟩

theorem Bridge.center (b : Bridge i p q r j) (u : Idx w) (a : Along q u) : w.get u = P := by
  have l := b.pq
  have d := b.qr
  have ne : p.val ≠ r.val := fun e => b.distinct (Fin.ext e)
  unfold Along at a l d
  have e : u.val = p.val ∨ u.val = r.val := by omega
  exact e.elim (fun e => (Fin.ext e).symm ▸ b.pP) (fun e => (Fin.ext e).symm ▸ b.rP)

noncomputable def exceptional (w : Word) : Finset (Idx w) := by
  classical
  exact (hs w).filter fun i => ¬ Regular i

theorem mem_exceptional : i ∈ exceptional w ↔ i ∈ hs w ∧ ¬ Regular i := by
  classical
  exact Finset.mem_filter

namespace Fold

variable {f : Fold w} {x n t : Site} {a b : ℕ}

structure Ready (f : Fold w) (a : ℕ) (x : Site) : Prop where
  clean : f.Clean a x
  joins : ∀ i ∈ hs w, f.pos i ∈ box a x → Regular i

theorem Ready.move (h : f.Ready a x) (ht : t ∈ dirs) (le : b+1 ≤ a := by omega) :
    f.Ready b (x+t) := by
  refine ⟨h.clean.move ht le,fun i hi m => h.joins i hi ?_⟩
  exact box_mono (box_add (adj_box (adj_add ht _)) m) (by omega)

theorem Ready.weaken (h : f.Ready a x) (le : b ≤ a := by omega) : f.Ready b x :=
  ⟨h.clean.weaken le,fun i hi m => h.joins i hi (box_mono m le)⟩

noncomputable def seedZone (f : Fold w) (a : ℕ) :=
  ((f.deficient ∪ exceptional w).image f.pos).biUnion (box a)

theorem ready_away (cap : Capped w) (h : x ∉ f.seedZone a) : f.Ready a x := by
  have no (i : Idx w) (m : f.pos i ∈ box a x) : i ∉ f.deficient ∪ exceptional w :=
    fun bad => h (Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ bad,box_symm m⟩)
  constructor
  · rintro y hy ⟨i,hi,rfl⟩
    exact f.sat_of_clean cap hi (fun d => no i hy (Finset.mem_union_left _ d))
  · intro i hi m
    by_contra wrong
    exact no i m (Finset.mem_union_right _ (mem_exceptional.mpr ⟨hi,wrong⟩))

theorem seedZone_bound (f : Fold w) (cap : Capped w) (a : ℕ) :
    (f.seedZone a).card ≤ (f.deficit + (exceptional w).card) * (2*a+1)^3 := by
  refine (thick_bound a _).trans (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (f.deficient_bound cap) _)

theorem Face.bridge (h : f.Face x n) (s : Syntax w) (d : f.Ready a x) :
    ∃ i p q r j, Bridge i p q r j ∧ f.pos i = x ∧ f.pos p = x+n := by
  obtain ⟨i,hi,rfl⟩ := h.occ
  obtain ⟨p,hp,ip,eq⟩ := h.private s (d.clean.here h.occ)
  obtain ⟨q,r,j,b⟩ := d.joins i hi (box_refl ..) p ip hp
  exact ⟨i,p,q,r,j,b,rfl,eq⟩

theorem advance {y z : Site} (e : Adj y z) (back : z ≠ y + -n)
    (side : ∀ t, Across n t → z ≠ y+t) : z = y+n := by
  have u : z = y + (z-y) := (add_sub_cancel _ _).symm
  by_cases eq : z-y = n
  · rw [← eq]
    exact u
  · have d : z-y ≠ -n := fun h => back (u.trans (congrArg (y+·) h))
    exact False.elim (side _ ⟨e,eq,d⟩ u)

end Fold
end CubicHP
