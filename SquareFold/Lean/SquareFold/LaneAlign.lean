module

public import SquareFold.LaneTriple

/-! Verify all four coordinates at every boundary in a sequence of
implications. A batch begins and ends without a residual obligation. -/
@[expose] public section
namespace SquareFold.Lane
variable {n m t k x j r a b y i : ℕ} {z w : Mark} {f g : ℕ → Mark}

def entry (k x j r : ℕ) := if r = 0 then plain (lower k x) else enter k x j r

theorem Reach.seed (hm : 0 < m) (hk : 1 ≤ k) (sz : k ≤ 2*m)
    (bw : b+1+weight (2*m-k) x=m) (h : r=0 → j=b) :
    Reach m t (entry k x j r) (enter k x j r) := by
  intro c gap val can no s
  rw [entry] at s
  split at s
  · rename_i hr
    have lo := bare_iff.mp s
    refine enter_iff.mpr ⟨lo,fun _ hi => ?_⟩
    obtain ⟨u,eq,p,q⟩ := reserved hm hk sz val can lo hi
    rw [residual eq q,hr,h hr]
    simp [forward,Projection.ones,Projection.zeros,List.replicate_sublist_iff]
    omega
  exact s

def Columns (n : ℕ) (x : Mark) (f : ℕ → Mark) :=
  View n x.base (fun j => (f j).base) ∧ View n x.k (fun j => (f j).k) ∧
    View n x.j (fun j => (f j).j) ∧ View n x.r (fun j => (f j).r)

def align (n : ℕ) (z w : Mark) (a b : ℕ) :=
  chain n z.base w.base a b && chain n z.k w.k 0 0 &&
  chain n z.j w.j 0 0 && chain n z.r w.r 0 0

def cursor (w : Mark) (a i : ℕ) : Mark :=
  ⟨read (B*w.base+a) i,read (B*w.k+0) i,read (B*w.j+0) i,read (B*w.r+0) i⟩

theorem chain_cursor {p q : ℕ → ℕ} (s : chain n x y a b) (p1 : View n x p)
    (q1 : View n y q) :
    read (B*y+a) 0 = a ∧ read (B*y+a) n = b ∧
    ∀ l, l < n → read (B*y+a) l = p l ∧ read (B*y+a) (l+1) = q l := by
  obtain ⟨ha,hb,e⟩ := of_decide_eq_true s
  refine ⟨head_digit ha,by rw [e,last_digit p1 hb],?_⟩
  intro l h
  exact ⟨by rw [e,before_digit h,p1.get h],by rw [next_digit ha,q1.get h]⟩

theorem align_ok (p : Columns n z f) (q : Columns n w g) (h : align n z w a b)
    (rows : ∀ l, l<n → Reach m t (f l) (g l)) : Range m t a b := by
  simp only [align,Bool.and_eq_true] at h
  have c := chain_cursor h.1.1.1 p.1 q.1
  have u := chain_cursor h.1.1.2 p.2.1 q.2.1
  have v := chain_cursor h.1.2 p.2.2.1 q.2.2.1
  have r := chain_cursor h.2 p.2.2.2 q.2.2.2
  have part (l : ℕ) (hl : l ≤ n) : Reach m t (plain a) (cursor w a l) := by
    induction l with
    | zero =>
      rw [cursor,c.1,u.1,v.1,r.1]
      exact fun _ _ _ _ _ a => a
    | succ l ih =>
      have first : cursor w a l = f l := by
        rw [cursor,(c.2.2 l hl).1,(u.2.2 l hl).1,(v.2.2 l hl).1,(r.2.2 l hl).1]
      have last : cursor w a (l+1) = g l := by
        rw [cursor,(c.2.2 l hl).2,(u.2.2 l hl).2,(v.2.2 l hl).2,(r.2.2 l hl).2]
      rw [last]
      exact (ih (by omega)).next (first.symm ▸ rows l hl)
  have e : cursor w a n = plain b := by rw [cursor,c.2.1,u.2.1,v.2.1,r.2.1]; rfl
  exact Reach.proves (e ▸ part n le_rfl)

end SquareFold.Lane
