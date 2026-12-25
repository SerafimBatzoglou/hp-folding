module

public import HP3D.Vertical

/-! Each station has three neighbors on the other face. We count
ordered pairs from both faces, so the two scan prices keep equal weight. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

inductive Way | flat | tilt | high deriving DecidableEq
open Way

def mateRow (k : ℕ) := 2*(k/2)+1-k%2

def peer (w : Way) (i : Ix) : Ix :=
  (if w = high then target (mateRow i.1) else mateRow i.1,
   if w = tilt then (earlier i.1 i.2).toNat else i.2)

def facing (s : Slide) (a : Gaps) (r : ℕ) (w : Way) := s.grid.filter fun i =>
  s.deep i ∧ s.forced a r false i ∧ s.forced a r false (peer w i)

def lateral (s : Slide) (a : Gaps) (r : ℕ) (w : Way) :=
  edgeClaims (s.facing a r w) old (old ∘ peer w)

theorem mate_level (k : ℕ) : level (mateRow k) = level k := by
  unfold level mateRow; omega

theorem mate_color (k : ℕ) : color (mateRow k) = 1-color k := by
  unfold color mateRow; omega

variable {s : Slide} {i : Ix} {a : Gaps} {r : ℕ} {w : Way}

theorem mate_inner (h : s.deep i) : s.interior (mateRow i.1,i.2) := by
  unfold deep at h
  simp only [interior,mateRow]; omega

theorem peer_info (h : s.deep i) (w : Way) :
    color (peer w i).1 = 1-color i.1 ∧
    level (peer w i).1 = level i.1 + (if w = high then side (color i.1) else 0) ∧
    ((peer w i).2:ℤ) = (i.2:ℤ) + (if w = tilt then side (color i.1) else 0) := by
  have b : s.active (mateRow i.1) := active_ok (mate_inner h)
  obtain ⟨_,e,c,_⟩ := s.target_ok b
  simp only [targetZ,mate_level,mate_color,side] at e c
  have := face i.1
  unfold deep at h
  cases w <;> simp [peer,c,mate_color,e,mate_level,earlier,side] <;> omega

theorem peer_ok (h : s.deep i) (w : Way) : s.interior (peer w i) := by
  obtain ⟨_,e,c⟩ := peer_info h w
  have := face i.1
  unfold deep at h
  unfold interior
  simp only [side,level] at e c
  split_ifs at e c <;> omega

theorem peer_scan (h : s.deep i) (w : Way) :
    odd (peer w i).1 = if w = high then !odd i.1 else odd i.1 := by
  have e := (peer_info h w).2.1
  have := face i.1
  split_ifs at e ⊢ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [level,side,odd,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at * <;>
    omega

theorem peer_near (h : s.deep i) (w : Way) : Adj (old i) (old (peer w i)) := by
  obtain ⟨c,z,x⟩ := peer_info h w
  change Step _ _
  simp only [step_delta,px,py,pz,c,z,x,add_sub_cancel_left]
  rcases face i.1 with e|e <;> rw [e] <;> cases w <;> decide

theorem peer_unique (h : s.deep i) {w v : Way} (e : peer w i = peer v i) : w = v := by
  have a := (peer_info h w).2
  rw [e,(peer_info h v).2.1,(peer_info h v).2.2] at a
  have := side_ne (face i.1)
  cases w <;> cases v <;> simp at a ⊢ <;> omega

theorem lateral_disjoint (s : Slide) (a : Gaps) (r : ℕ) {w v : Way} (g : w ≠ v) :
    Disjoint (s.lateral a r w) (s.lateral a r v) := by
  apply disjoint_left.mpr
  intro e u t
  obtain ⟨i,l,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,p⟩ := mem_image.mp t
  have eq : j = i := old_inj (congrArg Prod.fst p)
  subst j
  exact g (peer_unique (mem_filter.mp l).2.1 (old_inj (congrArg Prod.snd p.symm)))

theorem lateral_bonds (h : r+s.len ≤ a.length) (w : Way) :
    s.lateral a r w ⊆ bonds (s.deleted a r) (s.deleted a r) := by
  intro _ e
  obtain ⟨i,l,rfl⟩ := mem_image.mp e
  obtain ⟨_,b,p,q⟩ := mem_filter.mp l
  exact bond_mem.mpr ⟨forced_deleted h (deep_ok b) p,forced_deleted h (peer_ok b w) q,
    peer_near b w⟩

end
end HP3D.Lower.Slide
