module
public import TriAPX.SharedEnds

/-! Restrict to the local units of one level, large and small in
actual word order. Prescribed partners may be interchanged with
markers of the same label on another unit of the same residue. -/
@[expose] public section
namespace TriAPX
open Finset

namespace LocalUnit
variable {w : Word} (U : LocalUnit w)

def rootsOf := (univ : Finset (Fin 4)).biUnion fun i => {(U.pair i).u,(U.pair i).v}

theorem mem_rootsOf {a : Idx w} :
    a ∈ U.rootsOf ↔ ∃ i, a = (U.pair i).u ∨ a = (U.pair i).v := by
  simp [rootsOf]

theorem bounds {a : Idx w} (h : a ∈ U.rootsOf) :
    U.lo.val ≤ a.val ∧ a.val ≤ U.hi.val := by
  obtain ⟨i,m⟩ := U.mem_rootsOf.mp h
  have := U.span i
  have := (U.pair i).order
  rcases m with rfl|rfl <;> omega

end LocalUnit

/-- Palette requirements are stated entirely in terms of the
marker lengths of the generated word. -/
structure Level (w : Word) (p : ℕ) where
  n : ℕ
  item : Fin n → LocalUnit w
  ordered : ∀ i j, i.val < j.val → (item i).hi.val < (item j).lo.val
  reserved : ∀ i t, ∀ a ∈ markers w,
    (block w ((item i).pair t).u).card = (block w a).card →
    (a = ((item i).pair t).u ∨ a = ((item i).pair t).v) ∨
      ∃ j, i ≠ j ∧ a ∈ (item j).rootsOf
  period : ∀ i j, i.val < j.val → ∀ a ∈ (item i).rootsOf, ∀ b ∈ (item j).rootsOf,
    (block w a).card = (block w b).card → ∃ k : ℕ, j.val = i.val + k*p

namespace Level
variable {w : Word} {p s : ℕ} (L : Level w p) {f : Fold w}

theorem monotone {i j : Fin L.n} {a b : Idx w} (ha : a ∈ (L.item i).rootsOf)
    (hb : b ∈ (L.item j).rootsOf) (lt : i.val < j.val) : a.val < b.val :=
  (LocalUnit.bounds _ ha).2.trans_lt ((L.ordered _ _ lt).trans_le (LocalUnit.bounds _ hb).1)

def joins (f : Fold w) (page : Bool) (i j : Fin L.n) : Prop :=
  i.val < j.val ∧ ∃ a ∈ f.scan, f.page a = page ∧
    root w a.1 ∈ (L.item i).rootsOf ∧ root w a.2 ∈ (L.item j).rootsOf

instance (f : Fold w) (page : Bool) (i j : Fin L.n) : Decidable (L.joins f page i j) := by
  unfold joins
  infer_instance

def links (f : Fold w) (page : Bool) : Pairs :=
  (univ.filter fun u : Fin L.n × Fin L.n => L.joins f page u.1 u.2).image
    fun u => (u.1.val,u.2.val)

theorem in_links {page : Bool} {i j : Fin L.n} (h : L.joins f page i j) :
    (i.val,j.val) ∈ L.links f page :=
  mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem read {page : Bool} {e : ℕ × ℕ} (h : e ∈ L.links f page) :
    ∃ i j, L.joins f page i j ∧ (i.val,j.val) = e := by
  obtain ⟨⟨i,j⟩,m,t⟩ := mem_image.mp h
  exact ⟨i,j,(mem_filter.mp m).2,t⟩

theorem arches (cap : Isolated w) (tail : Tailed w s) (f : Fold w) (page : Bool) :
    Arches (L.links f page) p := by
  constructor
  · intro e he
    obtain ⟨i,j,h,rfl⟩ := L.read he
    exact h.1
  · intro e he
    obtain ⟨i,j,⟨lt,a,m,_,u,v⟩,rfl⟩ := L.read he
    exact L.period i j lt _ u _ v (f.scanned m).2.2.2
  intro e he d hd
  obtain ⟨i,j,⟨_,a,m,r,u,v⟩,rfl⟩ := L.read he
  obtain ⟨k,l,⟨_,b,n,t,x,y⟩,rfl⟩ := L.read hd
  intro ik kj
  by_contra! jl
  exact f.marker_pages cap tail m n
    ⟨L.monotone u x ik,L.monotone x v kj,L.monotone v y jl⟩ (r.trans t.symm)

def repairs (f : Fold w) :=
  Arches.touched (L.links f true) ∪ Arches.touched (L.links f false)

theorem repair_budget (cap : Isolated w) (tail : Tailed w s) (f : Fold w) :
    (L.repairs f).card*p ≤ 4*(L.n-1) := by
  have each (b : Bool) := (L.arches cap tail f b).count (m := L.n) (by
    intro e he
    obtain ⟨i,j,_,rfl⟩ := L.read he
    exact j.isLt)
  have a := Nat.mul_le_mul_right p (card_union_le
    (Arches.touched (L.links f true)) (Arches.touched (L.links f false)))
  rw [Nat.add_mul] at a
  unfold repairs
  have := each true
  have := each false
  omega

end Level
end TriAPX
