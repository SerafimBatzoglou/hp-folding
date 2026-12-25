module

public import CubicHP.IntervalRanks

/-! Empty stretches unpack into all their physical intervals.
Each crossing unpacks into exactly one interval, with the actual
entry bit, exit bit and intervening run length class. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
noncomputable section
open Run Circle

variable {w : Word} {i : Bool} {a b k : ℕ} {s : Stream}

theorem empty_stretch (l : a ≤ b) (r : b < size w)
    (all : ∀ t, a ≤ t → t ≤ b → site w i t) :
    (span w i a b).length = b-a ∧ ∀ z ∈ span w i a b, blank z := by
  induction b, l using Nat.le_induction with
  | base => simp [span,interval]
  | succ b u ih =>
    obtain ⟨d,e⟩ := ih (by omega) (fun t x y => all t x (by omega))
    have z : Edge w i b (b+1) :=
      ⟨by omega,r,all b u (by omega),all _ (by omega) le_rfl,fun _ _ _ => by omega⟩
    rw [span_add w i u (by omega),z.word]
    constructor
    · rw [List.length_append,d,List.length_singleton]; omega
    intro c h
    rcases List.mem_append.mp h with h|h
    · exact e c h
    rw [List.mem_singleton.mp h,atom,ite_eq_left rfl]
    split <;> decide

theorem empty_block {n : ℕ} (e : Bool) (l : s.length = n-1)
    (b : ∀ z ∈ s, blank z) :
    Unpack (own (Run.encode (Run.level n) e).val) s := by
  have v : e.toNat ≤ 1 := by cases e <;> decide
  let q := (Run.encode (Run.level n) e).val
  have h : q = 2*min 2 (n-1) + e.toNat := rfl
  change Unpack (own q) s
  by_cases j : n ≤ 1
  · have u := List.length_eq_zero_iff.mp (show s.length = 0 by omega)
    rw [u,own,ite_eq_left (by omega)]
    exact .nil
  rw [own,ite_eq_right (by omega)]
  by_cases g : n = 2
  · rw [ite_eq_left (by omega)]
    have z : s.length = 1 := by omega
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp z
    exact (Block.one (b y (by simp))).single
  rw [ite_eq_right (by omega)]
  exact (Block.many (by omega) b).single

theorem blanks (e : Bool) (l : a ≤ b) (r : b < size w)
    (all : ∀ t, a ≤ t → t ≤ b → site w i t) :
    Unpack (own (Run.encode (Run.level (b+1-a)) e).val) (span w i a b) := by
  obtain ⟨d,g⟩ := empty_stretch l r all
  exact empty_block e (by omega) g

theorem cross_code (x : Fin 3) (p q : Bool) :
    crossing (cross p.toNat (Run.encode x q).val) := by
  have h : ∀ (x : Fin 3) (p q : Bool), crossing (cross p.toNat (Run.encode x q).val) :=
    by decide +kernel
  exact h x p q

theorem cross_span (e : Edge w i a b) (t : a+1 < b) :
    Unpack [cross (direct w a).toNat
      (Run.encode (Run.level (b-a-1)) (direct w (b-1))).val] (span w i a b) := by
  rw [e.word,atom,ite_eq_right t.ne']
  exact (Block.hit (cross_code _ _ _)).single

theorem front_span (p : Shape w k) :
    Unpack (Run.letters w false false k) (span w false (lo w k+1) (hi w k)) := by
  have u := p.first
  have v := p.last
  have z := p.bound
  have h : Edge w false k (hi w k) := by
    refine ⟨by omega,z,p.even k u le_rfl,p.after,?_⟩
    intro t a b
    unfold site
    rw [p.odd t a b]
    decide
  have g := blanks (i := false) (a := lo w k+1) (b := k) (direct w k) (by omega)
    (by omega : k < size w) (fun t a b => p.even t a b)
  rw [show k+1-(lo w k+1) = x w k by unfold x; omega] at g
  have c := cross_span h v
  rw [span_add w false (show lo w k+1 ≤ k by omega) h.lt.le]
  have e : (Run.encode (Run.level (x w k)) (direct w k)).val % 2 =
      (direct w k).toNat := by
    simp only [Run.encode]
    have : (direct w k).toNat ≤ 1 := by cases direct w k <;> decide
    omega
  simp only [Run.letters,Cell.line,view,Cell.raw,chunk,cell,Cell.pair,y,
    Bool.false_eq_true,↓reduceIte,Run.x] at *
  unfold cross at c ⊢
  rw [e]
  rw [Nat.mod_eq_of_lt (show (direct w k).toNat < 2 by cases direct w k <;> decide)] at c
  exact g.append c

theorem rear_span (p : Shape w k) :
    Unpack (Run.letters w true false k) (span w true (lo w k) (hi w k-1)) := by
  have u := p.first
  have v := p.last
  have z := p.bound
  have h : Edge w true (lo w k) (k+1) := by
    refine ⟨by omega,by omega,p.before,p.odd _ (by omega) v,?_⟩
    intro t a b
    unfold site
    rw [p.even t a (by omega)]
    decide
  have g := blanks (i := true) (a := k+1) (b := hi w k-1) (direct w (hi w k-1))
    (by omega) (by omega : hi w k-1 < size w) (fun t a b => p.odd t a (by omega))
  rw [show hi w k-1+1-(k+1) = y w k by unfold y; omega] at g
  have c := cross_span h (by omega)
  rw [show k+1-lo w k-1 = x w k by unfold x; omega, Nat.add_sub_cancel] at c
  rw [span_add w true h.lt.le (by omega)]
  exact c.append g

end
end CubicHP.Ratio.Frontier.Interval
