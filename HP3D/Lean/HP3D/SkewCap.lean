module

public import HP3D.SkewZone

/-! Join the central entry to the first row and pass the entire unused suffix through the last tip to an extremal point. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads
variable {w n : ℕ} {f r : Bool} {u : Cell} {p q : Tip} {m : ℕ}

theorem safe_shell (h : u ∈ shell w n) : safe w f u := by
  cases f <;> simp [shell,safe] at h ⊢ <;> omega

theorem cap {b t y : Gaps} {k : ℕ} {A : Finset Site} {S : Set Cell}
    (h : Chain t S p q k A A 0) (g : S ⊆ shell w n)
    (e : (entry w f).Close p) (x : q.x=Pads.boundary w r) (z : r=(!f) → q.z≠0)
    (l : 2+p.cost < Lower.span b) (a : 2*radius w n+5 ≤ Lower.span y) :
    Half (radius w n) f (b++t++y) (9+k+4) ((Prism.place w f).carry A) := by
  obtain ⟨s',i,c,o,_⟩ := h.use
  have p' := h.first.trans g
  have t' := h.last.trans g
  let m := Lower.span y-(spur q r).cost-2
  have mc := spur_cost q r
  have b₀ : 2*radius w n ≤ m := by unfold m; omega
  have init := Tip.bridge e (Disjoint.mono_right p' (apart_entry ..))
    (w:=b) (by rw [entry_cost]; exact l) A
  have r₁ := init.join c (by
    rintro v (r|r) t
    · exact (Set.disjoint_left.mp (apart_entry ..) r (g (i t))).elim
    exact o _ t r)
  have ext := Tip.leave (side q r) m
  rw [show (spur q r).cost+2+m=Lower.span y by unfold m; omega] at ext
  have j := keep ((endpoints y ext).mono (Set.Subset.refl _) le_rfl (empty_subset _)) A
  have r₂ := r₁.join j (by
    rintro v ((a|b)|c) t
    · exact (avoid x z t a).elim
    · exact escape x t (p' b).1 (p' b).2.1
    exact escape x t (g (i c)).1 (g (i c)).2.1)
  rw [empty_union,union_empty,zero_add,add_zero] at r₂
  have t₀ := tip_height t'
  have q₀ : q.z-m ≤ -((radius w n:ℕ):ℤ) := by omega
  have r₃ := r₂.transform (Prism.place w f) (t:=zone (radius w n) f (q.z-m)) (by
    rintro v (((u|u)|u)|u)
    · have k := entry_ray u
      apply Skew.in_zone (by cases f <;> simp [safe,Pads.outside] at k ⊢ <;> omega) <;> omega
    · have := p' u
      apply Skew.in_zone (safe_shell this) <;> have := this.2.2.2 <;> omega
    · have := g (i u)
      apply Skew.in_zone (safe_shell this) <;> have := this.2.2.2 <;> omega
    have m := exit_bounds (f:=f) x u
    exact Skew.in_zone m.1 m.2.1 (m.2.2.trans t₀.2))
  rw [begin_at] at r₃
  refine ⟨_,_,q₀,?_,r₃⟩
  cases f <;> simp [Prism.place,Frame.pos,Prism.sign,spur]

end HP3D.Profile.Runs.Skew
