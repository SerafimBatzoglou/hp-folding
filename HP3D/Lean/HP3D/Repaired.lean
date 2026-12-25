module

public import HP3D.RepairMask

/-! Greedy two-gap repairs. Only the proposed H station after an
unresolved request can be missing from the credited row. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def skipped (n m : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => asking n m i && !skipped n m i

namespace Row
variable (w : Row) {a : Gaps} {m i : ℕ}

def keep (a : Gaps) (m i : ℕ) : Finset Site :=
  if skipped a.length m i then
    if a[i]? = some 1 then {site (w.entrance i)} else ∅
  else {site (w.pointAt i)}

theorem reserve_one {j : ℕ} (hi : i < a.length) (g : 0 < a[i])
    (b : ℕ → ℤ) (m : ℕ) (s : j = i) :
    w.owns j ⊆ w.use (requests a m) b i := by
  subst j
  intro p t
  refine .inl ⟨?_,t⟩
  rw [List.getElem?_eq_getElem (by simpa using hi),requests_get,Option.getD_some]
  split <;> omega

theorem requested {s : Space} (r : Reserved w.pointAt s a.length)
    (long : ∀ i (hi : i < a.length), asking a.length m i → 2 ≤ a[i])
    (next : ∀ i (hi : i+1 < a.length), asking a.length m i → 0 < a[i+1])
    (hold : ∀ i (hi : i < a.length), 0 < a[i] → w.owns i ⊆ s i)
    (edge : ∀ i (hi : i < a.length), asking a.length m i ≠ true →
      Placed [a[i]] (edgeZone (w.pointAt i) (w.pointAt (i+1)) (s i))
        (w.pointAt i) (w.pointAt (i+1)) 5 {site (w.pointAt i),site (w.pointAt (i+1))}) :
    Schedule a w.pointAt s (fun i => skipped a.length m i = false) (w.keep a m) := by
  refine ⟨r,rfl,?_,?_⟩
  · simp [keep]
  intro i hi live
  by_cases t : asking a.length m i = true
  · have k := (Bool.and_eq_true _ _).mp t
    have r := of_decide_eq_true k.2
    have p : 0 < a[i] := lt_of_lt_of_le (by decide) (long _ hi t)
    have q := next _ r t
    have u : skipped a.length m (i+1) = true := by rw [skipped,t,live]; rfl
    have v : skipped a.length m (i+2) = false := by rw [skipped,u]; simp
    have z := w.repair i _ (hold i hi p) (hold _ r q) _ _ p q
    refine ⟨i+2,{site (w.pointAt i),site (w.pointAt (i+2))} ∪
      Elbow.saved (w.entrance i) (w.entrance (i+1)) a[i] a[i+1],by omega,r,v,?_,?_⟩
    · rw [slice_two a i r,show i+2-i = 2 by omega]; exact z
    intro k x y
    rcases (show k = i ∨ k = i+1 ∨ k = i+2 by omega) with rfl|rfl|rfl <;>
      simp [keep,live,u,v,List.getElem?_eq_getElem r,Elbow.saved]
    split <;> simp
  have u : skipped a.length m (i+1) = false := by simp [skipped,t]
  have z := edge i hi t
  refine ⟨i+1,{site (w.pointAt i),site (w.pointAt (i+1))},by omega,hi,u,?_,?_⟩
  · rw [slice_one _ _ hi,show i+1-i = 1 by omega]
    apply z.mono _ le_rfl (Subset.refl _)
    rintro p (rfl|rfl|r)
    · exact .inl ⟨_,le_rfl,by omega,rfl⟩
    · exact .inl ⟨_,by omega,le_rfl,rfl⟩
    exact .inr ⟨i,le_rfl,by omega,r⟩
  intro k x y
  rcases (show k = i ∨ k = i+1 by omega) with rfl|rfl <;> simp [keep,live,u]

theorem schedule (h : Ready a m) {b : ℕ → ℤ} (g : Allocation (requests a m) b) :
    Schedule a w.pointAt (w.use (requests a m) b) (fun i => skipped a.length m i = false)
      (w.keep a m) := by
  have l := w.layout g
  refine w.requested ⟨w.simple _,fun i _ j _ => w.clear _ _ i j,?_⟩
    (fun i hi t => h.long i hi ((Bool.and_eq_true _ _).mp t).1)
    (fun i hi t => h.next i hi ((Bool.and_eq_true _ _).mp t).1)
    (fun _ hi p => w.reserve_one hi p b m rfl) ?_
  · intro i hi j hj
    exact l.apart _ (by simpa using hi) _ (by simpa using hj)
  intro i hi t
  have z := l.edges i (by simpa using hi)
  rw [requests_get,ite_eq_right t] at z
  exact z

def loss (n m : ℕ) :=
  ((range n).filter fun j => m.testBit j).image fun j => site (w.pointAt (j+1))

theorem loss_size (n m : ℕ) : (w.loss n m).card ≤ Menu.ones m n := by
  rw [Scan.ones_card]
  exact card_image_le

theorem repaired (h : Ready a m) :
    ∃ B, Placed a (w.band a.length) (w.pointAt 0) (w.pointAt a.length) (5*a.length) B ∧
    stations w.pointAt a.length ⊆ B ∪ w.loss a.length m := by
  obtain ⟨b,hb⟩ := h.slots
  obtain ⟨B,t,g⟩ := (w.schedule h hb).assemble
  refine ⟨B,t.mono ?_ le_rfl (Subset.refl _),?_⟩
  · rintro p (⟨i,hi,rfl⟩|⟨i,_,(⟨_,s⟩|⟨_,s⟩)⟩)
    · exact ⟨rfl,.inl ⟨i,hi,rfl⟩⟩
    · exact ⟨s.2.1,.inr s.2.2⟩
    exact ⟨s.2.1,.inr s.2.2⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := station_mem.mp hz
  by_cases u : skipped a.length m i = true
  · cases i with
    | zero => contradiction
    | succ j =>
      rw [skipped,asking] at u
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr hi,((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp u).1).1⟩,rfl⟩)
  exact mem_union_left _ (g i hi (by simp [keep,u]))

end Row
end HP3D.Lower
