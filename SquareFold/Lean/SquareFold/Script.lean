module

public import SquareFold.Build

/-! A schedule specified entirely by H ranks in the selected circle.
The Boolean validator and score prediction need only short gaps. -/
@[expose] public section
namespace SquareFold.Circle
open Rung

structure Move (n : ℕ) where
  rule : Rule
  x : Fin n
  y : Fin n
  u : Fin n
  v : Fin n
deriving Repr

variable {n : ℕ} {X Y : Fin n → ℤ} {i j : Fin n} {m : Move n} {r : Mask}

def delta (X : Fin n → ℤ) (i j : Fin n) (m : Move n) : Data :=
  ⟨X m.x-X i,X j-X m.y,X m.u-X i,X j-X m.v⟩

def Test (X : Fin n → ℤ) (i j : Fin n) (r : Mask) (m : Move n) :=
  X i < X m.x ∧ X m.x < X m.y ∧ X m.y < X j ∧ Rule.valid r (delta X i j m) m.rule

instance (X : Fin n → ℤ) (i j : Fin n) (r : Mask) (m : Move n) :
    Decidable (Test X i j r m) := by unfold Test; infer_instance

def after (X : Fin n → ℤ) (i j : Fin n) (r : Mask) (m : Move n) :=
  Rule.out r (delta X i j m) m.rule

def check (X : Fin n → ℤ) : Fin n → Fin n → Mask → List (Move n) → Bool
  | _,_,_,[] => true
  | i,j,r,m::ms => decide (Test X i j r m) && check X m.x m.y (after X i j r m) ms

def price (X : Fin n → ℤ) : Fin n → Fin n → List (Move n) → ℕ
  | _,_,[] => 0
  | i,j,m::ms => Rule.bonus (delta X i j m) m.rule + Layer.point (X m.y-X m.x) +
    price X m.x m.y ms

def Tracks (X Y : Fin n → ℤ) :=
  ∀ i j, X i < X j → Stretch (X j-X i) (Y j-Y i)

theorem Tracks.strict (a : Tracks X Y) (h : X i < X j) : Y i < Y j := by
  have := (a i j h).bound
  omega

theorem Tracks.localData (a : Tracks X Y) (t : Test X i j r m) :
    Extends (delta X i j m) (delta Y i j m) := by
  refine ⟨a _ _ t.1,a _ _ t.2.2.1,?_,?_,?_,?_⟩ <;>
    simp only [delta,Data.b,Data.f] <;> intro h
  · exact a _ _ (by omega)
  · convert a m.u m.x (by omega) using 1 <;> omega
  · exact a _ _ (by omega)
  · convert a m.y m.v (by omega) using 1 <;> omega

variable {N R : ℤ} {M : ℤ → Prop}

structure AtRung (Y : Fin n → ℤ) (i j : Fin n) (N R : ℤ) (M : ℤ → Prop) : Prop where
  arc : R = Y j-Y i
  outer : R < N
  marks : ∀ k, M (Y k-Y i)

def piece (a : Tracks X Y) (s : AtRung Y i j N R M) (t : Test X i j r m) :
    Built N R M r (after X i j r m) (delta Y i j m)
      (Rule.bonus (delta X i j m) m.rule + Layer.point (X m.y-X m.x)) := by
  have eq := s.arc
  have h := a m.x m.y t.2.1
  apply expand m.rule t.2.2.2 _ (a.localData t) _ _ s.outer
  · refine ⟨?_,?_,s.marks m.x,?_,s.marks m.u,?_⟩
    · simpa only [sub_self] using s.marks i
    · rw [eq]; exact s.marks j
    · rw [show R - (delta Y i j m).e = Y m.y-Y i by simp only [delta]; omega]
      exact s.marks m.y
    · rw [show R - (delta Y i j m).c = Y m.v-Y i by simp only [delta]; omega]
      exact s.marks m.v
  · rw [show R - (delta Y i j m).d - (delta Y i j m).e = Y m.y-Y m.x by
      simp only [delta]; omega]
    exact h
  · have := a.strict t.2.1
    simp only [delta]
    omega

theorem AtRung.advance {o : Mask} {k : ℕ} (s : AtRung Y i j N R M)
    (p : Built N R M r o (delta Y i j m) k) :
    AtRung Y m.x m.y N p.seg.inner p.seg.remap := by
  have eq := s.arc
  have d := p.left
  have e := p.right
  simp only [delta] at d e
  refine ⟨by unfold Segment.inner; omega,p.seg.inner_lt.trans s.outer,?_⟩
  intro k
  unfold Segment.remap
  rw [show p.seg.d+(Y k-Y m.x)=Y k-Y i by omega]
  exact s.marks k

/-- Build the actual drawing from the Boolean check. The tail depends
on the shifted labels and only on the promised mask of its predecessor. -/
def interpret {i j : Fin n} {R : ℤ} {M : ℤ → Prop} {r : Mask}
    (a : Tracks X Y) (s : AtRung Y i j N R M)
    (m : Move n) (ms : List (Move n)) (ok : check X i j r (m::ms) = true) :
    Schedule N R M r.rays (price X i j (m::ms)) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  let p := piece a s ok.1
  rw [price]
  match ms with
  | [] => exact .last p.seg
  | u::us =>
    have tail := interpret (r := after X i j r m) a (s.advance p) u us ok.2
    exact .more p.seg (by rw [p.output]; exact tail)
termination_by structural ms

end SquareFold.Circle
