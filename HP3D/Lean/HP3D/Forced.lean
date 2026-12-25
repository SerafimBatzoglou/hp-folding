module

public import HP3D.SlidePairs

/-! A miss with no preceding unmatched long must start a repair. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

def firstD : Profile.Test := fun a i => missed a i && !missed a (i-1)
def lead (single : Bool) := if single then bothAt firstD oneNext else firstD

def forced (s : Slide) (a : Gaps) (r : ℕ) (single : Bool) (i : Ix) :=
  s.lookup (lead single) a r i.1 i.2 && s.lookup reserved a r (target i.1) i.2

variable {s : Slide} {i : Ix} {a : Gaps} {r : ℕ} {d : Bool}

theorem before_inner (v : s.interior i) : s.inner i.1 (earlier i.1 i.2) := by
  unfold interior at v
  have := face i.1
  unfold inner band earlier later side; omega

theorem index_ok (v : s.interior i) : i.1 ≤ s.last ∧ i.2 < s.w := by
  unfold interior at v
  unfold last; omega

theorem starts (h : r+s.len ≤ a.length) (v : s.interior i)
    (b : s.lookup firstD a r i.1 i.2) (c : s.lookup reserved a r (target i.1) i.2) :
    s.Fell a r i.1 i.2 := by
  have hk := (index_ok v).1
  have e := before_inner v
  obtain ⟨j,l,t⟩ := s.frame_has hk e.1
  have p : (s.frame i.1).port (j+1:ℕ) = i.2 := by
    rw [s.next_port,t,earlier,add_sub_cancel_right]
  have u := inner_ok v
  rw [recurrence h hk u,blocked_band _ _ (active_ok v) u.1,recurrence h hk e,blocked]
  rw [s.lookup_eq h hk u.1 (internal hk e t) p,firstD,Bool.and_eq_true,
    Bool.not_eq_true',← add_assoc,Nat.add_sub_cancel] at b
  rw [s.lookup_eq h hk u.1 (internal hk e t) p,s.lookup_eq h hk e.1 l t]
  simp [← add_assoc,b.1,b.2,c]

theorem forced_fell (h : r+s.len ≤ a.length) (v : s.interior i)
    (b : s.forced a r d i) :
    s.Fell a r i.1 i.2 ∧ (d = true → s.Saved a r i) := by
  obtain ⟨f,c⟩ := Bool.and_eq_true _ _ |>.mp b
  cases d
  · exact ⟨starts h v f c, by simp⟩
  change s.lookup (bothAt firstD oneNext) a r i.1 i.2 = true at f
  rw [lookup_both,Bool.and_eq_true] at f
  have u := starts h v f.1 c
  exact ⟨u,fun _ => ⟨v,u,f.2⟩⟩

theorem lead_reserved (b : s.lookup (lead d) a r i.1 i.2) :
    s.lookup reserved a r i.1 i.2 := by
  have m : s.lookup firstD a r i.1 i.2 := by
    cases d
    · exact b
    rw [lead,ite_eq_left rfl,lookup_both,Bool.and_eq_true] at b
    exact b.1
  have e (a : Gaps) (j : ℕ) (p : firstD a j) : reserved a j := by
    simp only [firstD,missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at p
    simp [reserved,Profile.positive,show Scan.gap a j ≠ 0 by omega]
  unfold lookup oriented at m ⊢
  by_cases g : odd i.1 = true <;> simp only [g,ite_true,Bool.false_eq_true,ite_false,
    opposite] at m ⊢ <;> exact e _ _ m

theorem forced_deleted (h : r+s.len ≤ a.length) (v : s.interior i)
    (b : s.forced a r false i) : old i ∈ s.deleted a r :=
  deleted_mem.mpr ⟨grid_mem.mpr (index_ok v),.inr (forced_fell h v b).1⟩

theorem forced_moved {B : Finset Site} (h : r+s.len ≤ a.length)
    (u : ∀ k ≤ s.last, s.checked a r k B)
    (v : s.interior i) (b : s.forced a r true i) : moved i ∈ B \ s.plane :=
  (restored h u).moved i (mem_filter.mpr
    ⟨grid_mem.mpr (index_ok v),(forced_fell h v b).2 rfl⟩)

end
end HP3D.Lower.Slide
