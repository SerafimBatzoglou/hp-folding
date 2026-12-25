module

public import CubicHP.Belt

/-! Removing the padding and measuring certified contacts using the
original, linear HP score. The rotation can cross either endpoint. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Circle
noncomputable section

def tick (w : Word) (a i : ℕ) := (2*period w-a+i)%period w
def letter (w : Word) (a t : ℕ) := w[(a+t)%period w]? = some Letter.H

variable {w : Word} {a i j : ℕ} {f : Line}

theorem tick_lt (w : Word) (a i : ℕ) : tick w a i < period w :=
  Nat.mod_lt _ (by have := period_long w; omega)

theorem tick_next (w : Word) (a i : ℕ) :
    tick w a (i+1) = (tick w a i+1)%period w := by
  rw [tick,tick,Nat.mod_add_mod,Nat.add_assoc]

theorem rewind (h : a ≤ 2*period w) (v : i < period w) :
    (a + tick w a i)%period w = i := by
  rw [tick,Nat.add_mod_mod,show a+(2*period w-a+i) = i+period w+period w by omega]
  simp [Nat.mod_eq_of_lt v]

theorem advance (h : a ≤ 2*period w) (v : i < period w) :
    tick w a ((a+i)%period w) = i := by
  rw [tick,Nat.add_mod_mod,show 2*period w-a+(a+i) = i+period w+period w by omega]
  simp [Nat.mod_eq_of_lt v]

theorem Circuit.adjacent (c : Circuit f (period w)) (a i : ℕ) :
    Adj (f (tick w a i)) (f (tick w a (i+1))) := by
  have h := tick_lt w a i
  have q := c.step _ h
  rw [tick_next]
  rcases Nat.eq_or_lt_of_le (show tick w a i+1 ≤ period w from h) with e|l
  · rw [e,Nat.mod_self,← c.loop]
    rwa [e] at q
  rwa [Nat.mod_eq_of_lt l]

def unroll (c : Circuit f (period w)) (h : a ≤ 2*period w) : Fold w where
  pos i := f (tick w a i.val)
  unique := by
    intro i j e
    have := period_long w
    have z := c.simple _ (tick_lt w a i.val) _ (tick_lt w a j.val) e
    apply Fin.ext
    rw [← rewind h (show i.val < period w by omega),z,rewind h (by omega)]
  step := by
    intro i j e
    rw [← e]
    exact c.adjacent a _

/-- Ordered *cycle* times, including a check in the wrap direction. -/
structure Contact (w : Word) (a : ℕ) (f : Line) (i j : ℕ) : Prop where
  bound : j < period w
  gap : i+1 < j
  wrap : j+1 < i + period w
  first : letter w a i
  last : letter w a j
  touch : Adj (f i) (f j)

def counted (g : Fold w) :=
  (hs w).sigma fun u => (hs w).filter fun v => u.val+1 < v.val ∧ Adj (g.pos u) (g.pos v)

theorem counted_card (g : Fold w) : (counted g).card = g.score := by
  rw [counted,Finset.card_sigma,Fold.score]

def times (a : ℕ) (x : Σ _ : Idx w, Idx w) : ℕ × ℕ :=
  let i := tick w a x.1.val
  let j := tick w a x.2.val
  (min i j,max i j)

theorem letter.witness (h : a ≤ 2*period w) (v : i < period w) (l : letter w a i) :
    ∃ u ∈ hs w, tick w a u.val = i := by
  obtain ⟨q,r⟩ := List.getElem?_eq_some_iff.mp l
  exact ⟨⟨_,q⟩,mem_hs.mpr r,advance h v⟩

theorem Contact.count (c : Circuit f (period w)) (h : a ≤ 2*period w)
    (z : Contact w a f i j) :
    ∃ x ∈ counted (unroll c h), times a x = (i,j) := by
  obtain ⟨q,g,r,u,v,d⟩ := z
  obtain ⟨x,hx,ex⟩ := letter.witness h (by omega) u
  obtain ⟨y,hy,ey⟩ := letter.witness h q v
  have ne : x.val ≠ y.val := by
    intro e
    rw [e,ey] at ex
    omega
  have fwd : x.val+1 ≠ y.val := by
    intro e
    rw [← e,tick_next,ex,Nat.mod_eq_of_lt (by omega)] at ey
    omega
  have rev : y.val+1 ≠ x.val := by
    intro e
    rw [← e,tick_next,ey] at ex
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ period w from q) with m|m
    · rw [m,Nat.mod_self] at ex
      omega
    rw [Nat.mod_eq_of_lt m] at ex
    omega
  have touch : Adj ((unroll c h).pos x) ((unroll c h).pos y) := by
    change Adj (f (tick w a x.val)) (f (tick w a y.val))
    rwa [ex,ey]
  rcases lt_or_gt_of_ne ne with t|t
  · refine ⟨⟨x,y⟩,Finset.mem_sigma.mpr ⟨hx,Finset.mem_filter.mpr ⟨hy,⟨show x.val+1 < y.val by omega,touch⟩⟩⟩,?_⟩
    simp [times,ex,ey,min_eq_left (show i ≤ j by omega),max_eq_right (show i ≤ j by omega)]
  refine ⟨⟨y,x⟩,Finset.mem_sigma.mpr ⟨hy,Finset.mem_filter.mpr ⟨hx,⟨show y.val+1 < x.val by omega,adj_symm touch⟩⟩⟩,?_⟩
  simp [times,ex,ey,min_eq_right (show i ≤ j by omega),max_eq_left (show i ≤ j by omega)]

/-- A union of distinct certified edges gives a lower bound with no
loss for H residues near the cut. -/
theorem unroll_score (c : Circuit f (period w)) (h : a ≤ 2*period w)
    (edges : Finset (ℕ × ℕ)) (ok : ∀ x ∈ edges, Contact w a f x.1 x.2) :
    edges.card ≤ (unroll c h).score := by
  rw [← counted_card]
  apply Finset.card_le_card_of_surjOn (times a)
  rintro ⟨i,j⟩ e
  exact Contact.count c h (ok (i,j) e)

end
end CubicHP.Ratio.Weave
