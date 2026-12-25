module
public import TriAPX.ObserveTest

/-! Count exactly the bypasses between any two indices that do
not cut through a local unit. This includes every test terminal. -/
@[expose] public section
namespace TriAPX.RowTests
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f} {C : Chord P} {e m : ℤ}
    (B : RowTests C e m) {a b : Idx w}

def free (a : Idx w) := C.lo ≤ a ∧ a ≤ C.hi ∧
  ∀ i, a ≤ (B.item i).lo ∨ (B.item i).hi ≤ a

theorem outside : B.free C.y.1 ∧ B.free C.x.2 := by
  have l : B.free C.lo := ⟨le_rfl,C.inside.2.1,fun i => .inl (B.inside i).1⟩
  have r : B.free C.hi := ⟨C.inside.2.1,le_rfl,fun i => .inr (B.inside i).2⟩
  rcases C.endpoints with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> exact ⟨by assumption,by assumption⟩

theorem free_entry (i : Fin B.n) : B.free (B.entry i) := by
  obtain ⟨l,h⟩ := B.inside i
  obtain ⟨x,y,z⟩ := B.limits i
  have lo : (B.item i).lo ≤ B.entry i := by unfold entry; split; exact le_rfl; exact x.trans (y.le.trans z)
  have hi : B.entry i ≤ (B.item i).hi := by unfold entry; split; exact x.trans (y.le.trans z); exact le_rfl
  refine ⟨l.trans lo,hi.trans h,?_⟩
  intro j
  rcases lt_trichotomy i j with u|rfl|v
  · exact .inl (hi.trans (B.order _ _ u).le)
  · unfold entry
    split <;> simp
  exact .inr ((B.order _ _ v).le.trans lo)

theorem retained (h : B.free a) : a ∈ B.skips.keep := by
  apply B.skips.survives ⟨h.1,h.2.1⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ univ.image B.edge from hx)
  exact (h.2.2 i).imp (fun u => u.trans (B.limits i).1)
    (fun v => (B.limits i).2.2.trans v)

def crossed (a b : Idx w) :=
  univ.filter fun i => a ≤ (B.item i).lo ∧ (B.item i).hi ≤ b

theorem between (l : B.free a) (r : B.free b) :
    B.skips.betweenEdges a b = (B.crossed a b).image B.edge := by
  ext t
  rw [Skips.betweenEdges,mem_filter]
  constructor
  · rintro ⟨h,u,v⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show t ∈ univ.image B.edge from h)
    obtain ⟨x,y,z⟩ := B.limits i
    have p := (l.2.2 i).resolve_right (lt_of_le_of_lt u (y.trans_le z)).not_ge
    have q := (r.2.2 i).resolve_left (lt_of_le_of_lt x (y.trans_le v)).not_ge
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,p,q⟩,rfl⟩
  intro h
  obtain ⟨i,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,u,v⟩ := mem_filter.mp m
  exact ⟨mem_image_of_mem B.edge (mem_univ i),u.trans (B.limits i).1,(B.limits i).2.2.trans v⟩

theorem edge_inj : Function.Injective B.edge := by
  have lt {i j : Fin B.n} (l : i < j) : (B.edge i).1 < (B.edge j).1 :=
    (B.limits i).2.1.trans (B.before l)
  intro i j eq
  rcases lt_trichotomy i j with l|rfl|l
  · exact ((lt l).ne (congrArg Prod.fst eq)).elim
  · rfl
  exact ((lt l).ne (congrArg Prod.fst eq.symm)).elim

end TriAPX.RowTests
