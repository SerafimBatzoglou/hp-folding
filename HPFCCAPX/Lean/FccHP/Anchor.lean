module

public import FccHP.Partner

/-! An arbitrary black boundary point admits a large front chart.
The construction needs no assumption that the point is a bend. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x z t d v p q : Site} {n : ℕ} {B : Finset Site}

theorem Uniform.run (a : f.Uniform B z d) (b : Frame d v p q)
    (r : f.Reach B z x) (bx : x ∈ f.black) (margin : box (n+2) x ⊆ B) :
    x+n • v ∈ f.black ∧ f.Reach B z (x+n • v) := by
  induction n with
  | zero =>
    rw [zero_nsmul,add_zero]
    exact ⟨bx,r⟩
  | succ i ih =>
    obtain ⟨l,m⟩ := ih (fun _ hy => margin (box_mono hy (by omega)))
    rw [succ_nsmul,← add_assoc]
    exact a.axial b m (fun _ hy => margin
      (box_mono (box_add (along_box b.axis x i) hy) (by omega))) l

theorem Uniform.chart (a : f.Uniform B z d) (b : Frame d v p q)
    (r : f.Reach B z x) (bx : x ∈ f.black) (margin : box (3*n+2) x ⊆ B) :
    ∃ h l, f.Chart x d v p q n h l := by
  let s := x+n • (-v)
  have ex : s ∈ box n x := along_box (dir_neg b.axis) x n
  have inner : box (n+n+2) s ⊆ B :=
    fun _ e => margin (box_mono (box_add ex e) (by omega))
  obtain ⟨bs,rs⟩ : s ∈ f.black ∧ f.Reach B z s :=
    a.run b.reverse r bx (fun _ hy => margin (box_mono hy (by omega)))
  have row : f.Row x s d v (n+n) := by
    intro i hi
    obtain ⟨bi,ri⟩ : s+i • v ∈ f.black ∧ f.Reach B z (s+i • v) :=
      a.run b rs bs (fun _ hy => inner (box_mono hy (by omega)))
    have opp := (f.mem_opps.mp ((a.pair _ ri).1 bi)).2
    exact ⟨iff_of_true bx bi, fun e => opp (iff_of_true bi (e.mp bx))⟩
  have clean : f.Clean (n+n+2) s := fun y hy => (a.clean y (inner hy)).here
  obtain ⟨h,l⟩ := advance_rows b clean row
  obtain ⟨u,k⟩ := advance_rows b.exchange clean row
  refine ⟨h,u,l,k,?_⟩
  rw [l.zero]
  change x + n • (-v) + n • v = x
  rw [neg_nsmul,add_assoc,neg_add_cancel,add_zero]

/-- Radius 75n+55 suffices for n rows to both sides of any black
boundary site. A frame exists and all frames for this normal work. -/
theorem anchor (c : f.Clean (75*n+55) x) (bx : x ∈ f.black) (o : t ∈ f.opps x) :
    ∃ d ∈ dirs, (∃ v p q, Frame d v p q) ∧
      ∀ v p q, Frame d v p q → ∃ h l, f.Chart x d v p q n h l := by
  have c' : f.Clean (25*(3*n+2)+5) x := c.shrink (by omega)
  obtain ⟨d,e,a⟩ := interface c' o
  have u : f.Uniform (box (3*n+2) x) x d :=
    ⟨fun _ hy => c.shift hy, a⟩
  exact ⟨d,e,Frame.exists_frame e,fun _ _ _ b =>
    u.chart b (.start (box_refl _ _)) bx (Finset.Subset.refl _)⟩

theorem chart_at (c : f.Clean (300*n+130) x) (bx : x ∈ f.black) (o : t ∈ f.opps x) :
    ∃ d v p q h l, Frame d v p q ∧ f.Chart x d v p q (4*n+1) h l ∧
      ∀ y, f.Reach (box n x) x y → onPatch d v (4*n+1) h l y := by
  obtain ⟨d,_,⟨v,p,q,b⟩,a⟩ := anchor (n := 4*n+1) (c.shrink (by omega)) bx o
  obtain ⟨h,l,k⟩ := a _ _ _ b
  exact ⟨d,v,p,q,h,l,b,k,fun _ hy => k.contains b (by omega) (c.shrink (by omega)) hy⟩

end FccHP.Fold
