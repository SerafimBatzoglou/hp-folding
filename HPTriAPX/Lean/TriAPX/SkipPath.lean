module
public import TriAPX.Decode

/-! The retained indices of any set of compatible contact shortcuts
still form a unit walk in their induced order. -/
@[expose] public section
namespace TriAPX.Skips
open Finset
variable {w : Word} {f : Fold w} {l r i j : Idx w} {a : Edge w}
    (K : Skips f l r)

theorem bounds (h : i ∈ K.keep) : l ≤ i ∧ i ≤ r :=
  mem_Icc.mp (mem_sdiff.mp h).1

theorem outside (h : i ∈ K.keep) (m : a ∈ K.edges) : i ≤ a.1 ∨ a.2 ≤ i := by
  by_contra! n
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨_,m,mem_Ioo.mpr n⟩)

theorem survives (h : l ≤ i ∧ i ≤ r)
    (avoid : ∀ a ∈ K.edges, i ≤ a.1 ∨ a.2 ≤ i) : i ∈ K.keep := by
  by_contra n
  obtain ⟨a,m,u,v⟩ := K.missing h n
  exact (avoid a m).elim u.not_ge v.not_ge

theorem left_end (le : l ≤ r) : l ∈ K.keep :=
  K.survives ⟨le_rfl,le⟩ (fun _ m => .inl (K.within _ m).1)

theorem right_end (le : l ≤ r) : r ∈ K.keep :=
  K.survives ⟨le,le_rfl⟩ (fun _ m => .inr (K.within _ m).2)

theorem limits (m : a ∈ K.edges) : a.1 < a.2 := by
  have h := ((f.mem_contacts (i := a.1) (j := a.2)).mp (K.contact a m)).2.2.2
  exact Fin.lt_def.mpr (by omega)

theorem kept (m : a ∈ K.edges) : a.1 ∈ K.keep ∧ a.2 ∈ K.keep := by
  obtain ⟨u,v⟩ := K.within a m
  have t := (K.limits m).le
  refine ⟨K.survives ⟨u,t.trans v⟩ ?_,K.survives ⟨u.trans t,v⟩ ?_⟩
  · intro b n
    by_cases e : a = b
    · exact .inl (e ▸ le_rfl)
    exact (K.separate _ m _ n e).imp_left t.trans
  intro b n
  by_cases e : a = b
  · exact .inr (e ▸ le_rfl)
  exact (K.separate _ m _ n e).imp_right (fun z => z.trans t)

theorem unit (hi : i ∈ K.keep) (hj : j ∈ K.keep) (lt : i < j)
    (gap : ∀ b ∈ K.keep, i < b → j ≤ b) : Adj (f.pos i) (f.pos j) := by
  by_cases eq : i.val+1 = j.val
  · exact f.step _ _ eq
  have z := Fin.lt_def.mp lt
  let b : Idx w := ⟨i.val+1,by omega⟩
  have u : i < b := Fin.lt_def.mpr (by dsimp [b]; omega)
  have v : b < j := Fin.lt_def.mpr (by dsimp [b]; omega)
  have no : b ∉ K.keep := fun m => v.not_ge (gap b m u)
  obtain ⟨a,m,x,y⟩ := K.missing
    ⟨(K.bounds hi).1.trans u.le,v.le.trans (K.bounds hj).2⟩ no
  obtain ⟨p,q⟩ := K.kept m
  have le := (K.outside hi m).resolve_right (u.trans y).not_ge
  have ge := (K.outside hj m).resolve_left (x.trans v).not_ge
  have first : i = a.1 := le_antisymm le
    (le_of_not_gt (fun e => (x.trans v).not_ge (gap _ p e)))
  have last : j = a.2 := le_antisymm (gap _ q (u.trans y)) ge
  rw [first,last]
  exact ((f.mem_contacts (i := a.1) (j := a.2)).mp (K.contact a m)).2.2.1

end TriAPX.Skips
