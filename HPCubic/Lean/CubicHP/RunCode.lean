module

public import CubicHP.RunHistory

/-! Encode both full runs, keeping all three direct bits. Reversing
the reading swaps the run classes and the two outer bits. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run

structure Cell where
  a : Fin 3
  b : Fin 3
  enter : Bool
  mid : Bool
  exit : Bool

def level (n : ℕ) : Fin 3 := ⟨min 2 (n-1),by omega⟩

def encode (m : Fin 3) (b : Bool) : Fin 6 :=
  ⟨2*m.val+b.toNat,by cases b <;> simp <;> omega⟩

def Cell.pair (c : Cell) : Pair := (encode c.a c.mid,encode c.b c.exit)
def Cell.swap (c : Cell) : Cell := ⟨c.b,c.a,c.exit,c.mid,c.enter⟩

theorem Cell.next_bit (c : Cell) : next c.pair % 2 = c.exit.toNat := by
  have aux (n : ℕ) : (n%2 + if n < 2 then 0 else 2) % 2 = n%2 := by
    split <;> omega
  rw [next,aux]
  have h : c.exit.toNat ≤ 1 := by cases c.exit <;> decide
  simp only [Cell.pair,encode]
  omega

theorem short {n : ℕ} {e : Bool} (p : 0 < n) (h : (encode (level n) e).val < 2) :
    n = 1 := by
  simp only [encode,level] at h
  omega

theorem Span.widths {p : ℕ → Prop} {L j a b d : ℕ} {e f : Bool}
    (s : Span p L j a b) (u : d < 2 → LocalPlan.singleton p j) :
    Widths p L j d (encode (level a) e,encode (level b) f) := by
  obtain ⟨x,y,h,g⟩ := s
  have two (l : j+2 < L) (n : ¬p (j+2)) : 2 ≤ b := by
    by_contra! k
    rw [show b = 1 by omega] at y
    exact n (y l)
  refine ⟨?_,?_,?_,u⟩
  · intro l n
    have := two l n
    simp only [encode,level]
    omega
  · intro l n m
    have := two (by omega) n
    have t : b ≠ 2 := by rintro rfl; exact m (y l)
    simp only [encode,level]
    omega
  intro l n
  have t : a ≠ 1 := fun q => x q l n
  simp only [encode,level]
  omega

noncomputable section
open Circle Finset

def direct (w : Word) (i : ℕ) := decide (Retain.stamp w i + 1 = Retain.stamp w (i+1))

def cell (w : Word) (k : ℕ) : Cell :=
  ⟨level (x w k),level (y w k),direct w (lo w k),direct w k,direct w (hi w k-1)⟩

def face (w : Word) (rev : Bool) (k : ℕ) :=
  if rev then (cell w k).swap else cell w k

def aligned (w : Word) (rev : Bool) (k : ℕ) :=
  if rev then left w ≤ origin w k else origin w k < left w

def link (w : Word) (rev : Bool) (i j : ℕ) :=
  if rev then Adjacent w j i else Adjacent w i j

def flag (w : Word) (rev : Bool) (k d : ℕ) :=
  d % 2 = (face w rev k).enter.toNat ∧
    (d < 2 → if rev then LocalPlan.singleton (opposite w) (back w k)
      else LocalPlan.singleton (primary w) (front w k))

variable {w : Word} {rev : Bool} {i j r d : ℕ}

theorem advance (a : i ∈ group w r) (b : j ∈ group w r) (t : link w rev i j) :
    flag w rev j (next (face w rev i).pair) := by
  rw [flag,Cell.next_bit]
  cases rev
  · simp only [link,face,Bool.false_eq_true,↓reduceIte] at t ⊢
    have h := touching (member a) (member b) t
    refine ⟨by simp [cell,h],fun e => front_history a b t ?_⟩
    unfold next at e
    split at e
    · exact short (member a).ypos (e := direct w (hi w i-1)) (by assumption)
    omega
  simp only [link,face,↓reduceIte] at t ⊢
  have h := touching (member b) (member a) t
  refine ⟨by simp [cell,Cell.swap,h],fun e => back_history b a t ?_⟩
  unfold next at e
  split at e
  · exact short (member a).xpos (e := direct w (lo w i)) (by assumption)
  omega

theorem accept (a : Shape w i) (b : aligned w rev i) (f : flag w rev i d) :
    AtSwitch w rev d i (face w rev i).pair := by
  cases rev
  · exact ⟨b,a.fwd.widths (e := direct w i) (f := direct w (hi w i-1)) f.2⟩
  exact ⟨b,a.rev.widths (e := direct w i) (f := direct w (lo w i)) f.2⟩

end
end CubicHP.Ratio.Frontier.Run
