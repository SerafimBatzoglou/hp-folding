module

public import FccHP.Trace

/-! A prefix with few increments of either type contains few bends.
Counting bends along the prefix gives a recoverable rank for its start. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {d p x y : Site} {i j n : ℕ} {b : Bool}

def Valid (f : Fold w) (d p x : Site) (n : ℕ) :=
  ∀ k ≤ n, f.trace d p x k ∈ f.black ∧ f.trace d p x k+d ∉ f.black

theorem BendAt.uniform (a : f.BendAt d x) (c : f.Clean (25*(n+1)+5) x) :
    f.Uniform (box (n+1) x) x d := by
  obtain ⟨t,_,l⟩ := interface c a.2.1
  have e : f.Uniform (box (n+1) x) x t := ⟨fun _ h => c.shift h,l⟩
  have eq := a.fixed e (.start (box_refl _ _))
    (box_mono (adj_box (f.mem_opps.mp a.2.1).1) (by omega))
  rwa [eq] at e

theorem BendAt.valid (a : f.BendAt d x) (h : Lane d p) (c : f.Clean (25*(n+1)+5) x) :
    f.Valid d p x n := by
  have u := a.uniform c
  intro k le
  obtain ⟨l,r⟩ := u.follow (n := k) h (.start (box_refl _ _)) a.1
    (fun _ e => box_mono e (by omega))
  exact ⟨l,fun t => (f.mem_opps.mp ((u.pair _ r).1 l)).2 (iff_of_true l t)⟩

theorem Valid.mono (a : f.Valid d p x n) (le : i ≤ n) : f.Valid d p x i :=
  fun k hk => a k (hk.trans le)

def bit (f : Fold w) (p x : Site) (b : Bool) : ℕ :=
  if decide (x+p ∈ f.black) = b then 1 else 0

def ticks (f : Fold w) (d p x : Site) (b : Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => f.ticks d p x b k + f.bit p (f.trace d p x k) b

def rank (f : Fold w) (d p x : Site) : ℕ → ℕ
  | 0 => if f.BendAt d x then 1 else 0
  | k+1 => f.rank d p x k + if f.BendAt d (f.trace d p x (k+1)) then 1 else 0

theorem bit_bound (f : Fold w) (p x : Site) (b : Bool) : f.bit p x b ≤ 1 := by
  unfold bit
  split <;> omega

theorem ticks_mono (f : Fold w) (d p x : Site) (b : Bool) (le : i ≤ n) :
    f.ticks d p x b i ≤ f.ticks d p x b n := by
  induction n with
  | zero => rw [show i = 0 by omega]
  | succ n ih =>
    by_cases e : i = n+1
    · exact e ▸ Nat.le_refl _
    · rw [ticks]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem rank_pos (a : f.BendAt d x) (p : Site) (n : ℕ) : 0 < f.rank d p x n := by
  induction n with
  | zero => simp [rank,a]
  | succ n ih => rw [rank]; omega

theorem hop_bit (h : Lane d p) (bx : x ∈ f.black) (wx : x+d ∉ f.black)
    (b : Bool) :
    (if f.BendAt d (f.hop d p x) then 1 else 0) ≤
      f.bit p x b + f.bit p (f.hop d p x) b := by
  by_cases a : f.BendAt d (f.hop d p x)
  · have o := hop_flip h bx wx a
    have e : f.hop d p x+p ∈ f.black ↔ x+p ∉ f.black :=
      ⟨fun l r => o (iff_of_true r l),fun l => by by_contra r; exact o (iff_of_false l r)⟩
    by_cases m : x+p ∈ f.black <;> cases b <;> simp [bit,a,e,m]
  · simp [a]

theorem Valid.rank_le (a : f.Valid d p x n) (h : Lane d p) (b : Bool) :
    f.rank d p x n ≤ 1 + 2*f.ticks d p x b n + f.bit p (f.trace d p x n) b := by
  induction n with
  | zero => rw [rank]; split <;> omega
  | succ n ih =>
    obtain ⟨l,r⟩ := a n (by omega)
    have step := hop_bit h l r b
    have prev := ih (a.mono (by omega))
    rw [rank,ticks,trace]
    omega

theorem rank_unique (ax : f.BendAt d x) (ay : f.BendAt d y)
    (u : f.Valid d p x i) (v : f.Valid d p y j)
    (endpt : f.trace d p x i = f.trace d p y j)
    (eq : f.rank d p x i = f.rank d p y j) : x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨endpt,rfl⟩
    | succ j =>
      have e : f.BendAt d (f.trace d p y (j+1)) := endpt ▸ (show f.BendAt d (f.trace d p x 0) from ax)
      have l := rank_pos ay p j
      simp only [rank,ax,e,ite_true] at eq
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have e : f.BendAt d (f.trace d p x (i+1)) := endpt.symm ▸ (show f.BendAt d (f.trace d p y 0) from ay)
      have l := rank_pos ax p i
      simp only [rank,ay,e,ite_true] at eq
      omega
    | succ j =>
      rw [rank,rank,endpt] at eq
      have last := congrArg (f.hop d (d-p)) endpt
      obtain ⟨bx,wx⟩ := u i (by omega)
      obtain ⟨by',wy⟩ := v j (by omega)
      rw [trace,trace,hop_back bx wx,hop_back by' wy] at last
      obtain ⟨l,m⟩ := ih (u.mono (by omega)) (v.mono (i := j) (by omega))
        last (Nat.add_right_cancel eq)
      exact ⟨l,congrArg Nat.succ m⟩

end FccHP.Fold
