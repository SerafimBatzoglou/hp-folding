module

public import CubicHP.DoubleTime

/-! A track of a double is the return climb of a single, transformed
by a signed permutation of coordinates. Its offset selects which of
two disjoint diagonal bands it occupies. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def rise (o top : Bool) (p : Site) : Site :=
  (if o then Y p-1 else -X p, if o then -X p else Y p-2, if top then -Z p else Z p+1)

def peg (o top : Bool) (k : ℕ) : Site := ((k:ℤ)+(if o then 1 else 0),k,if top then 1 else 0)

structure Lane (o top : Bool) (n : ℕ) (p : Site) : Prop where
  x : 0 ≤ X p
  y : 0 ≤ Y p
  xmax : X p ≤ (n:ℤ) + (if o then 1 else 0)
  ymax : Y p ≤ n
  lo : (if o then 1 else -1) ≤ X p - Y p
  hi : X p - Y p ≤ (if o then 2 else 0)
  z : if top then 1 ≤ Z p else Z p ≤ 0
  base : Y p = 0 → X p ≤ 1 → Z p = (if top then 1 else 0)

def track (o top : Bool) (a : Clock) (n : ℕ) : Line :=
  fun i => rise o top (Single.climb true a n i)

section
variable {p q : Site} {o t o' t' : Bool} {n m : ℕ}

theorem rise_inj (o t : Bool) : Function.Injective (rise o t) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  cases o <;> cases t <;> simp [rise,X,Y,Z] <;> omega

def rot (o t : Bool) (p : Site) : Site :=
  (if o then Y p else -X p, if o then -X p else Y p, if t then -Z p else Z p)

theorem rise_adj (o t : Bool) (a : Adj p q) : Adj (rise o t p) (rise o t q) := by
  have s := (show ∀ b c, ∀ d ∈ dirs, rot b c d ∈ dirs by decide) o t _ a
  have h : rise o t q - rise o t p = rot o t (q-p) := by
    cases o <;> cases t <;> simp [rise,rot,X,Y,Z,Prod.mk_sub_mk] <;> omega
  unfold Adj
  rwa [h]

theorem Lane.unique (a : Lane o t n p) (b : Lane o' t' m p) : o = o' ∧ t = t' := by
  have := a.z
  have := b.z
  have := a.lo
  have := b.lo
  have := a.hi
  have := b.hi
  constructor
  · cases o <;> cases o' <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega
  cases t <;> cases t' <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem Lane.zone (a : Lane o t n p) : Zone p := by
  have := a.x
  have := a.y
  have := a.lo
  have := a.hi
  refine ⟨a.x,by omega,by omega,?_,?_,?_⟩
  · split_ifs at * <;> omega
  · split_ifs at * <;> omega
  intro x y
  have := a.base y (by omega)
  split at this <;> omega

theorem Lane.ray (k z : ℕ) (l : k ≤ n) (c : Bool) (e : c → 0 < k)
    (d : 0 < z) (b : k = 0 → z = 1) (o t : Bool) :
    Lane o t n (rise o t (Single.ray true c k z)) := by
  cases o <;> cases t <;> cases c <;> constructor <;>
    simp [rise,Single.ray,X,Y,Z] at * <;> omega

end

variable {n i k : ℕ} {a : Clock}

theorem track_run (o t : Bool) (r : Single.Rhythm true a n) :
    Weave.Run (track o t a n) (a n) :=
  ⟨fun _ x _ y e => r.simple x y (rise_inj o t e),fun _ l => rise_adj _ _ (r.step l)⟩

theorem track_at (o t : Bool) (r : Single.Rhythm true a n) (l : k ≤ n) :
    track o t a n (a k) = peg o t k := by
  rw [track,r.at_anchor l]
  cases o <;> cases t <;> simp [rise,Single.anchor,Single.ray,peg,X,Y,Z] <;> omega

theorem track_lane (o t : Bool) (r : Single.Rhythm true a n) (l : i ≤ a n) :
    Lane o t n (track o t a n i) := by
  have z : a 0 = 0 := r.start
  obtain ⟨u,b,g⟩ := r.found l
  simp only [track,Single.climb,Single.climbAt]
  split
  · rename_i h
    have p : 0 < Single.level a n i := h.1.resolve_left (by simp)
    apply Lane.ray _ _ u _ (fun _ => p)
    · rw [Single.previous,ite_eq_right p.ne']
      have := g p
      omega
    omega
  apply Lane.ray _ _ u _ (by simp) (by omega)
  intro e
  rw [e,z] at b ⊢
  omega

end CubicHP.Ratio.Double
