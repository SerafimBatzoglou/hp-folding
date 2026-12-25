module

public import FccHP.Row
public import FccHP.Boxes

/-! A finite two-sided sheet of translation pairs around an arbitrary clean bend. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x y d v p q : Site} {n k : ℕ}

/-- The first n+1 axial rows of a face. In going from row i to row i+1
the left end uses one of two steps and the width decreases by one. -/
structure Half (f : Fold w) (base start d v p : Site) (n k : ℕ) (h : ℕ → Site) : Prop where
  zero : h 0 = start
  step : ∀ i < n, h (i+1) = h i+p ∨ h (i+1) = h i+p-d
  rows : ∀ i ≤ n, f.Row base (h i) d v (k + (n-i))

theorem advance_rows (b : Frame d v p q) (c : f.Clean (k+n+2) x)
    (r : f.Row y x d v (k+n)) : ∃ h, f.Half y x d v p n k h := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => x, rfl, by intro i hi; omega, fun i _ => by simpa using r⟩
  | succ n ih =>
    have side (i : ℕ) (hi : i ≤ k+n+1) : f.Clear (x+i • v) :=
      (c.shift (s := 2) (along_box b.axis x i)).clear
    have top (i : ℕ) (hi : i ≤ k+n) : f.Clear (x+i • v+p) :=
      (c.shift (s := 2) (box_add (along_box b.axis x i) (adj_box (adj_add b.up _)))).clear
    rw [← Nat.add_assoc] at r
    obtain ⟨a,ha,ra⟩ : ∃ a, (a = x+p ∨ a = x+p-d) ∧ f.Row y a d v (k+n) := by
      rcases r.advance b side top with l|l
      · exact ⟨_,Or.inl rfl,l⟩
      · exact ⟨_,Or.inr rfl,l⟩
    have near : Adj x a := by
      rcases ha with e|e
      · rw [e]; exact adj_add b.up x
      · rw [e,show x+p-d = x+(p-d) by abel]
        exact adj_add b.shifted x
    obtain ⟨h,d'⟩ := ih (c.shift (adj_box near)) ra
    let H : ℕ → Site := fun i => Nat.casesOn i x h
    refine ⟨H,rfl,?_,?_⟩
    · rintro (_|i) hi
      · change h 0 = x+p ∨ h 0 = x+p-d
        rw [d'.zero]
        exact ha
      · exact d'.step i (by omega)
    · rintro (_|i) hi
      · rw [Nat.sub_zero,← Nat.add_assoc]
        exact r
      · rw [Nat.succ_sub_succ_eq_sub]
        exact d'.rows i (by omega)

structure Chart (f : Fold w) (x d v p q : Site) (n : ℕ) (top bot : ℕ → Site) : Prop where
  plus : f.Half x (x+n • (-v)) d v p n n top
  minus : f.Half x (x+n • (-v)) d v q n n bot
  center : top 0 + n • v = x

structure Patch (f : Fold w) (x d v p q : Site) (n : ℕ) (top bot : ℕ → Site) : Prop
    extends f.Chart x d v p q n top bot where
  middle : ∀ i ≤ n+n, f.opps (top 0 + i • v) = fan (top 0 + i • v) (top 0 + i • v + d)

/-- For every half-width n, a bad-site-free cube of radius 3n+2 around the
five-neighbor end of a bend suffices for a patch of 2n+1 rows. -/
theorem patch_of_bend (b : Frame d v p q) (o : f.opps x = fan x (x+d))
    (c : f.Clean (3*n+2) x) : ∃ top bot, f.Patch x d v p q n top bot := by
  let a := x+n • (-v)
  have clean : f.Clean (n+n+2) a := c.shift (along_box (dir_neg b.axis) x n)
  have g (i : ℕ) (hi : i ≤ n+n) : f.Clear (a+i • v) :=
    (clean.shift (s := 2) (along_box b.axis a i)).clear
  obtain ⟨e,l⟩ : f.Same x a ∧ f.opps a = fan a (a+d) :=
    bend_run b.reverse o (fun i _ => (c.shift (s := 2) (along_box (dir_neg b.axis) x i)).clear)
  have r : f.Row x a d v (n+n) := by
    intro i hi
    obtain ⟨s,m⟩ := bend_row b l g i hi
    exact ⟨e.trans s, fun a' => m (e.symm.trans a')⟩
  obtain ⟨u,hu⟩ := advance_rows b clean r
  obtain ⟨v',hv⟩ := advance_rows b.exchange clean r
  refine ⟨u,v',⟨hu,hv,?_⟩,?_⟩
  · rw [hu.zero]
    change x + n • (-v) + n • v = x
    rw [neg_nsmul,add_assoc,neg_add_cancel,add_zero]
  · intro i hi
    rw [hu.zero]
    exact (bend_run b l (fun j hj => g j (hj.trans hi))).2

theorem outside_zone_patch (e : Adj x y) (o : f.opps x = fan x y)
    (h : x ∉ f.badZone (3*n+2)) :
    ∃ v p q top bot, Frame (y-x) v p q ∧ f.Patch x (y-x) v p q n top bot := by
  obtain ⟨v,p,q,b⟩ := Frame.exists_frame e
  obtain ⟨u,l,hp⟩ := patch_of_bend b (by rw [show x+(y-x) = y by abel]; exact o) (away_clean h)
  exact ⟨v,p,q,u,l,b,hp⟩

end FccHP.Fold
