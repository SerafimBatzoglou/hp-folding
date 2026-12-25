module

public import FccHP.Adjacent

/-! Alternating prefixes starting at either end of a piece. Their first
halves are disjoint, even when they belong to the same piece. -/
@[expose] public section
namespace FccHP
variable {w : Word} {i j : Idx w} {k r s : ℕ}

/-- Direction of the unique alternating edge when the start is an endpoint. -/
def toRight (i : Idx w) : Prop := ∃ j ∈ alt i, i.val+1 = j.val
instance (i : Idx w) : Decidable (toRight i) := by unfold toRight; infer_instance

def arm (i : Idx w) (r : ℕ) : Idx w :=
  let a := if toRight i then i.val+r else i.val-r
  if h : a < w.length then ⟨a,h⟩ else i

theorem arm_zero (i : Idx w) : arm i 0 = i := by simp [arm]

def Tip (i : Idx w) := (alt i).card = 1

structure LongTip (k : ℕ) (i : Idx w) : Prop where
  one : Tip i
  room : if toRight i then i.val+2*k ≤ w.length else 2*k ≤ i.val+1
  chain : ∀ n, n+1 < 2*k → arm i (n+1) ∈ alt (arm i n)

theorem LongTip.right (h : LongTip k i) (d : toRight i) (m : r < 2*k) :
    (arm i r).val = i.val+r := by
  have l := h.room
  rw [ite_eq_left d] at l
  simp [arm,d,show i.val+r < w.length by omega]

theorem LongTip.left (h : LongTip k i) (d : ¬toRight i) (m : r < 2*k) :
    (arm i r).val + r = i.val := by
  have l := h.room
  rw [ite_eq_right d] at l
  simp [arm,d,show i.val-r < w.length by omega]
  omega

theorem LongTip.distinct (h : LongTip k i) (a : r < 2*k) (b : s < 2*k)
    (e : arm i r = arm i s) : r = s := by
  by_cases d : toRight i
  · have l := h.right d a
    have t := h.right d b
    rw [e] at l
    omega
  · have l := h.left d a
    have t := h.left d b
    rw [e] at l
    omega

theorem LongTip.tip_at (h : LongTip k i) (a : r+1 < 2*k) (g : Tip (arm i r)) : r = 0 := by
  by_contra n
  have l := alt_symm (h.chain (r-1) (by omega))
  rw [show r-1+1 = r by omega] at l
  have q := h.chain r a
  have eq := Finset.card_le_one.mp (show (alt (arm i r)).card ≤ 1 from g.le) _ l _ q
  have := h.distinct (by omega) a eq
  omega

theorem LongTip.touching (u : LongTip k i) (v : LongTip k j) (a : r < k) (b : s < k)
    (e : arm i r = arm j s) : i = j ∧ r = s := by
  have inside {l t : Idx w} (h : LongTip k l) (tip : Tip t)
      (same : (toRight l ∧ l.val ≤ t.val ∧ t.val+1 < l.val+2*k) ∨
        (¬toRight l ∧ t.val ≤ l.val ∧ l.val+1 < t.val+2*k)) : l = t := by
    rcases same with ⟨d,m,g⟩|⟨d,m,g⟩
    · have y := h.right (r := t.val-l.val) d (by omega)
      have eq : arm l (t.val-l.val) = t := Fin.ext (by omega)
      have n := h.tip_at (r := t.val-l.val) (by omega) (by rw [eq]; exact tip)
      exact Fin.ext (by omega)
    · have y := h.left (r := l.val-t.val) d (by omega)
      have eq : arm l (l.val-t.val) = t := Fin.ext (by omega)
      have n := h.tip_at (r := l.val-t.val) (by omega) (by rw [eq]; exact tip)
      exact Fin.ext (by omega)
  have hit := congrArg Fin.val e
  have eq : i = j := by
    by_cases d : toRight i <;> by_cases m : toRight j
    · have g := u.right (r := r) d (by omega)
      have l := v.right (r := s) m (by omega)
      by_cases ij : i.val ≤ j.val
      · exact inside u v.one (.inl ⟨d,ij,by omega⟩)
      · exact (inside v u.one (.inl ⟨m,by omega,by omega⟩)).symm
    · have g := u.right (r := r) d (by omega)
      have l := v.left (r := s) m (by omega)
      exact inside u v.one (.inl ⟨d,by omega,by omega⟩)
    · have g := u.left (r := r) d (by omega)
      have l := v.right (r := s) m (by omega)
      exact inside u v.one (.inr ⟨d,by omega,by omega⟩)
    · have g := u.left (r := r) d (by omega)
      have l := v.left (r := s) m (by omega)
      by_cases ij : j.val ≤ i.val
      · exact inside u v.one (.inr ⟨d,ij,by omega⟩)
      · exact (inside v u.one (.inr ⟨m,by omega,by omega⟩)).symm
  subst j
  exact ⟨rfl,u.distinct (by omega) (by omega) e⟩

namespace Fold
variable {f : Fold w}

def prefixPath (f : Fold w) (i : Idx w) (n : ℕ) := f.pos (arm i n)

theorem prefix_start (f : Fold w) (i : Idx w) : f.prefixPath i 0 = f.pos i := by
  rw [prefixPath,arm_zero]

theorem prefix_alt (f : Fold w) (h : LongTip k i) : f.Alternating k (f.prefixPath i) :=
  fun n l => f.alt_opp (h.chain n (by omega))

theorem prefix_disjoint (f : Fold w) {S : Finset (Idx w)} (h : ∀ i ∈ S, LongTip k i) :
    DisjointWalks S f.prefixPath k :=
  fun _ l _ m _ a _ b e => (h _ l).touching (h _ m) a b (f.unique e)

theorem tip_capacity {N : ℕ} {l u : ℤ} {S : Finset (Idx w)}
    (a b : f.Panel N) (short : 20*(u+1-l) ≤ (k : ℤ)) (length : 2 ≤ k)
    (room : -(N : ℤ) < l ∧ u < N) (wide : 21*k < N)
    (h : ∀ i ∈ S, LongTip k i)
    (s : ∀ i ∈ S, a.Starts l u k (f.pos i) ∨ b.Starts l u k (f.pos i)) :
    S.card < 5*(20*k) :=
  capacity a b short length room wide (f.prefix_disjoint h)
    (fun _ m => f.prefix_alt (h _ m)) (by intro i m; rw [prefix_start]; exact s i m)

end Fold
end FccHP
