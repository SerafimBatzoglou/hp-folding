module

public import CubicHP.GroundHook

/-! Complete a single once its raised part has been drawn.
A late ground contact can be added to any earlier collection. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Weave

/-- Join two closed time ranges across one more backbone step. -/
def attach (f : Line) (v : ℕ) (g : Line) : Line :=
  fun j => if j ≤ v then f j else g (j-(v+1))

variable {f g : Line} {v t d i j k : ℕ} {H : ℕ → Prop}

theorem attach_left (g : Line) (e : j ≤ v) : attach f v g j = f j := ite_eq_left e

theorem attach_right (f : Line) (e : v < j) : attach f v g j = g (j-(v+1)) :=
  ite_eq_right e.not_ge

theorem Run.attach (a : Run f v) (b : Run g t) (e : Adj (f v) (g 0))
    (dis : ∀ i ≤ v, ∀ j ≤ t, f i ≠ g j) : Run (Weave.attach f v g) (v+1+t) := by
  constructor
  · intro i hi j hj
    unfold Weave.attach
    split_ifs with x y y
    · exact a.simple _ x _ y
    · exact fun h => False.elim (dis i x _ (by omega) h)
    · exact fun h => False.elim (dis j y _ (by omega) h.symm)
    intro h
    have := b.simple _ (by omega) _ (by omega) h
    omega
  intro i hi
  rcases lt_trichotomy i v with l|rfl|l
  · rw [attach_left _ l.le,attach_left _ l]
    exact a.step i l
  · rw [attach_left _ le_rfl,attach_right _ (by omega),Nat.sub_self]
    exact e
  · rw [attach_right _ l,attach_right _ (by omega),show i+1-(v+1) = i-(v+1)+1 by omega]
    exact b.step _ (by omega)

theorem Wins.extend (a : Wins f v H k) (l : v ≤ d) (e : ∀ j ≤ v, g j = f j) :
    Wins g d H k := by
  obtain ⟨E,z,w⟩ := a
  refine ⟨E,z,fun x u => ?_⟩
  obtain ⟨b,h,p,q,t⟩ := w x u
  exact ⟨b.trans l,h,p,q,by rw [e _ (by omega),e _ b]; exact t⟩

theorem Wins.late (a : Wins f v H k) (e : ∀ i ≤ v, g i = f i)
    (l : v < j) (b : j ≤ d) (h : Hit g d H (i,j)) : Wins g d H (k+1) := by
  obtain ⟨E,z,w⟩ := a
  have fresh : (i,j) ∉ E := fun u => l.not_ge (w _ u).bound
  refine ⟨insert (i,j) E,?_,fun x u => ?_⟩
  · rw [Finset.card_insert_of_notMem fresh]
    omega
  rcases Finset.mem_insert.mp u with rfl|u
  · exact h
  obtain ⟨m,s,p,q,t⟩ := w x u
  exact ⟨by omega,s,p,q,by rw [e _ (by omega),e _ m]; exact t⟩

end Weave

namespace Single
open Weave

structure Raised (f : Line) (v : ℕ) : Prop extends Weave.Run f v where
  first : f 0 = (0,0,0)
  exit : f v = (0,2,-1)
  low : ∀ i, 0 < i → i ≤ v → Z (f i) < 0
  inside : ∀ i ≤ v, Home (f i) ∨ Outside false false false (f i)

def finish (f : Line) (v d : ℕ) := attach f v (hook ((d-v-3)/2))

variable {f : Line} {v d i k : ℕ} {H : ℕ → Prop}

theorem finish_left (d : ℕ) (e : i ≤ v) : finish f v d i = f i := attach_left _ e

theorem finish_right (f : Line) (d : ℕ) (e : v < i) :
    finish f v d i = hook ((d-v-3)/2) (i-(v+1)) := attach_right _ e

theorem Raised.run (a : Raised f v) (l : v+3 ≤ d) (o : (d-v)%2 = 1) :
    Weave.Run (finish f v d) d := by
  let h := (d-v-3)/2
  have e : d = v+1+(2*h+2) := by unfold h; omega
  change Weave.Run (attach f v (hook h)) d
  rw [e]
  apply a.toRun.attach (hook_run h)
  · rw [a.exit,hook_first]
    decide
  intro i u j _ w
  have g := hook_ground h j
  rw [← w] at g
  rcases i with _|i
  · rw [a.first] at g; simp [Y] at g
  have := a.low _ (by omega) u
  omega

theorem Raised.template (a : Raised f v) (l : v+3 ≤ d) (o : (d-v)%2 = 1)
    (p : Wins (finish f v d) d H k) : Template false false false d H k (finish f v d) := by
  refine ⟨a.run l o,(finish_left d (Nat.zero_le _)).trans a.first,?_,?_,p⟩
  · rw [finish_right _ _ (by omega),show d-(v+1) = 2*((d-v-3)/2)+2 by omega,hook_last]
  intro j u
  rcases le_or_gt j v with e|e
  · rw [finish_left _ e]
    exact a.inside _ e
  rw [finish_right _ _ e]
  exact hook_inside (by omega)

theorem Raised.paid (a : Raised f v) (l : v+3 ≤ d) (o : (d-v)%2 = 1)
    (p : Wins f v H k) : Template false false false d H k (finish f v d) :=
  a.template l o (p.extend (by omega) (fun _ e => finish_left _ e))

theorem Raised.corner (a : Raised f v) (l : v+3 ≤ d) (o : (d-v)%2 = 1)
    (p : Wins f v H k) (x : H 0) (y : H (d-1)) :
    Template false false false d H (k+1) (finish f v d) := by
  apply a.template l o
  apply p.late (i := 0) (j := d-1) (fun _ e => finish_left _ e) (by omega) (by omega)
  refine ⟨by simp,by simp; omega,x,y,?_⟩
  change Adj (finish f v d 0) (finish f v d (d-1))
  rw [finish_left _ (Nat.zero_le _),a.first,finish_right _ _ (by omega),
    show d-1-(v+1) = 2*((d-v-3)/2)+1 by omega,hook_corner]
  decide

theorem Raised.thirdLast (a : Raised f v) (l : v+5 ≤ d) (o : (d-v)%2 = 1)
    (p : Wins f v H k) (u : i ≤ v) (e : f i = (-1,2,-1)) (x : H i) (y : H (d-3)) :
    Template false false false d H (k+1) (finish f v d) := by
  apply a.template (by omega) o
  apply p.late (i := i) (j := d-3) (fun _ e => finish_left _ e) (by omega) (by omega)
  refine ⟨by simp,by simp; omega,x,y,?_⟩
  change Adj (finish f v d i) (finish f v d (d-3))
  rw [finish_left _ u,e,finish_right _ _ (by omega),
    show d-3-(v+1) = 2*((d-v-3)/2)-1 by omega,hook_late (by omega)]
  decide

end Single
end CubicHP.Ratio
