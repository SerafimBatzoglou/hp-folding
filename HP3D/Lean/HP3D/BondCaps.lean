module

public import HP3D.Bond

/-! A vertical credit can pay twice only between two relocated single partners at run heads. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

open FccHP Grid

theorem face_sep {s : Slide} {i : Ix} (h : s.deep i) (w : Way) :
    ¬Adj (Slide.moved i) (Slide.moved (peer w i)) := by
  obtain ⟨a,b,c⟩ := peer_info h w
  change ¬Step _ _
  simp only [step_delta,tip,px,py,pz,later,a,b,c,add_sub_cancel_left,
    show ∀ x r u v : ℤ, x+r-u-(x-v) = r-u+v by intros; omega]
  rcases face i.1 with f|f <;> rw [f] <;> cases w <;> decide

theorem simple {W : Finset Ix} {i j : Ix}
    (h : upper j = old i ∨ ¬(i ∈ W ∧ j ∈ W ∧ Adj (Slide.moved i) (Slide.moved j))) :
    Fund.capacity W i j ≤ 1 := by
  unfold Fund.capacity Fund.relocated Fund.original Fund.spent
  split_ifs <;> norm_num
  tauto

variable (k : Bond) {z : Scene}

theorem noninitial (h : ¬(F z ∧ F (k.step.go z))) : due k z = flag k.eligible z := by
  rw [due,initial,ite_eq_right h,zero_add]

theorem upper_one (h : k ≠ direct) : ∀ᶠ z in bulk, due k z ≤ 1 := by
  filter_upwards [k.covered,slant_eq,interior,deep,other_eq flat,other_eq tilt,other_eq high]
    with z e p d g f t u
  apply e.trans
  unfold fare Fund.money; split
  · apply simple
    cases k with
    | direct => contradiction
    | oblique =>
      left
      simp only [step,Move.go,p,Fund.diag_eq d]
    | opposite w =>
      right
      rintro ⟨_,_,v⟩
      apply face_sep g w
      cases w <;> simp only [step,Move.go,f,t,u] at v <;> exact v
  norm_num

theorem upper_two : ∀ᶠ z in bulk, due direct z ≤ 2 := by
  filter_upwards [direct.covered] with z e
  exact e.trans (money_le ..)

theorem single_only : ∀ᶠ z in bulk, 1 < due direct z → F₁ z ∧ F₁ (below.go z) := by
  filter_upwards [direct.covered,saved,below.via saved] with z e a b h
  have g : F z ∧ F (below.go z) := by
    by_contra k
    exact (not_lt_of_ge ((noninitial direct k).le.trans (flag_le ..))) h
  have q : 1 < fare below z := h.trans_le e
  unfold fare Fund.money at q
  split at q
  · have t : z.i ∈ Release.saves z.fits ∧ (below.go z).i ∈ Release.saves z.fits := by
      by_contra w
      exact not_le_of_gt q (simple (.inr (fun v => w ⟨v.1,v.2.1⟩)))
    exact ⟨F₁_iff.mpr ⟨g.1,(a.mp t.1).2⟩,F₁_iff.mpr ⟨g.2,(b.mp t.2).2⟩⟩
  norm_num at q

end Bond
end Scene
end
end HP3D.Profile
