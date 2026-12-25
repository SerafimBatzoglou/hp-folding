module

public import CubicHP.TrackFrontPad

/-! An internal joining ray may be used by the earlier piece
when the later piece leaves it immediately and never returns. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def tail (s : Board) (k : ℕ) := s.part k s.width

def splice (s : Board) (k : ℕ) (f g : Line) : Line :=
  fun i => if i ≤ s.time k then f i else move k (g (i-s.time k))

def Leaves (s : Board) (g : Line) :=
  ∀ i, 0 < i → i ≤ s.duration → 0 < X (g i) + Y (g i)

variable {s : Board} {k i j : ℕ} {f g : Line} {free : Bool}

theorem Draw.ceiling (h : s.Draw free f) (l : i ≤ s.duration) :
    X (f i) + Y (f i) ≤ 2*(s.width:ℤ) := by
  rcases l.eq_or_lt with rfl|u
  · rw [duration,h.pins _ le_rfl]
    simp [diag,X,Y]; omega
  have := (h.zone _ u).high
  omega

theorem Draw.splice (a : (s.upto k).Draw true f) (h : s.OK) (b : k < s.width)
    (z : (s.tail k).Draw free g) (e : (s.tail k).Leaves g) :
    s.Draw free (s.splice k f g) := by
  have t : (s.tail k).duration = s.duration-s.time k := part_length _ b.le
  have w : s.time k < s.duration := h.strict b le_rfl
  have left (i : ℕ) (l : i ≤ s.time k) : s.splice k f g i = f i := ite_eq_left l
  have right (i : ℕ) (l : s.time k ≤ i) :
      s.splice k f g i = move k (g (i-s.time k)) := by
    rcases l.eq_or_lt with rfl|v
    · have x : f (s.time k) = diag k := a.pins k le_rfl
      have y : g 0 = diag 0 := by
        simpa only [(h.part b.le le_rfl).first,tail] using z.pins 0 (Nat.zero_le _)
      rw [left _ le_rfl,x,Nat.sub_self,y,move_diag,Nat.add_zero]
    exact ite_eq_right v.not_ge
  have apart (i j : ℕ) (l : i ≤ s.time k) (m : s.time k < j) (u : j ≤ s.duration) :
      s.splice k f g i ≠ s.splice k f g j := by
    rw [left _ l,right _ m.le]
    have x : X (f i) + Y (f i) ≤ 2*(k:ℤ) := a.ceiling l
    have y := e (j-s.time k) (by omega) (by omega)
    intro p
    rw [p] at x
    simp only [move,X,Y] at x y
    omega
  constructor
  · constructor
    · intro i l j m c
      by_cases u : i ≤ s.time k
      · by_cases v : j ≤ s.time k
        · rw [left _ u,left _ v] at c
          exact a.run.simple i u j v c
        exact False.elim (apart i j u (by omega) m c)
      by_cases v : j ≤ s.time k
      · exact False.elim (apart j i v (by omega) l c.symm)
      rw [right _ (by omega),right _ (by omega)] at c
      have := z.run.simple (i-s.time k) (by omega) (j-s.time k) (by omega) (move_inj _ c)
      omega
    intro i l
    by_cases u : i < s.time k
    · rw [left _ u.le,left _ u]
      exact a.run.step i u
    rw [right _ (by omega),right _ (by omega),show i+1-s.time k=i-s.time k+1 by omega]
    exact move_adj _ (z.run.step _ (by omega))
  · intro i l
    by_cases u : i < s.time k
    · rw [left _ u.le]
      have p : Slab k true (f i) := a.zone _ u
      have := p.high
      exact ⟨p.side,p.depth,p.low,.inl (by omega)⟩
    rw [right _ (by omega)]
    exact Slab.shift b.le (z.zone _ (by omega))
  · intro i l
    by_cases u : i ≤ k
    · rw [left _ (h.le u b.le)]
      exact a.pins _ u
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    have p : g (s.time (k+r)-s.time k) = diag r := z.pins r (show r ≤ s.width-k by omega)
    rw [right _ (h.le (by omega) l),p,move_diag]
  have p : Wins (s.splice k f g) (s.time k) s.H (s.due k) :=
    a.score.extend le_rfl left
  have q := p.append (move_wins k z.score)
    (fun i _ => by rw [right _ (by omega),Nat.add_sub_cancel_left]) (fun _ _ x => x)
  rw [t,Nat.add_sub_of_le w.le,tail,part_charge s b.le,Nat.add_sub_of_le (h.mono b.le le_rfl)] at q
  exact q

end CubicHP.Ratio.Slide.Board
