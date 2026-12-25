module

public import CubicHP.Bends

/-! Local drawings are based at the origin and end at (1,1,0).
This file orients them on any track and proves the ordinary drawing. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm

variable {n d i j : ℕ} {b : Bool} {p q : Site} {xs ys : Tags}

def orient (n i : ℕ) (p : Site) : Site :=
  if i ≤ top n then (row n i + X p,row n i + Y p,Z p)
  else ((row n i:ℤ) - Y p,(row n i:ℤ) - X p,1-Z p)

def place (n : ℕ) (b : Bool) (i : ℕ) (p : Site) :=
  exchange (flip n b i) (orient n i p)

theorem place_inj (n : ℕ) (b : Bool) (i : ℕ) : Function.Injective (place n b i) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e
  have f := exchange_inj _ e
  unfold orient at f
  split at f <;> simp [X,Y,Z] at f ⊢ <;> omega

theorem exchange_adj (c : Bool) (a : Adj p q) : Adj (exchange c p) (exchange c q) := by
  cases c
  · exact a
  have m : ∀ v ∈ dirs, (Y v,X v,Z v) ∈ dirs := by decide
  have e : exchange true q - exchange true p = (Y (q-p),X (q-p),Z (q-p)) := by
    simp [exchange,X,Y,Z,Prod.mk_sub_mk]
  unfold Adj
  rw [e]
  exact m _ a

theorem place_adj (n : ℕ) (b : Bool) (i : ℕ) (a : Adj p q) :
    Adj (place n b i p) (place n b i q) := by
  apply exchange_adj
  have m : ∀ v ∈ dirs, (-Y v,-X v,-Z v) ∈ dirs := by decide
  unfold Adj
  unfold orient
  split
  · apply (congrArg (fun v => v ∈ dirs) (a₂ := q-p) ?_).mpr a
    ext <;> simp [X,Y,Z]
  apply (congrArg (fun v => v ∈ dirs) (a₂ := (-Y (q-p),-X (q-p),-Z (q-p))) ?_).mpr (m _ a)
  ext <;> simp [X,Y,Z]

theorem place_first (n : ℕ) (b : Bool) (i : ℕ) :
    place n b i (0,0,0) = center n b i := by
  unfold place center
  congr 1
  unfold orient
  split <;> simp [X,Y,Z]

theorem place_last (b : Bool) (u : i+1 < n) (v : i ≠ top n) :
    place n b i (1,1,0) = center n b (i+1) := by
  have e : flip n b i = flip n b (i+1) := by
    unfold flip
    split_ifs <;> first | omega | rfl
  unfold place center
  rw [e]
  congr 1
  unfold orient row
  split_ifs <;> simp [X,Y,Z] <;> omega

/-- Half-open containment allows the next drawing to own the shared endpoint. -/
structure Leg (n : ℕ) (b : Bool) (xs ys : Tags) (i d : ℕ) (f : Line) : Prop
    extends Run f d where
  first : f 0 = center n b i
  last : f d = center n b (i+1)
  inside : ∀ j < d, Slot n b xs ys i (f j)

theorem Leg.of_local {f : Line} (u : i+1 < n) (v : i ≠ top n) (r : Run f d)
    (a : f 0 = (0,0,0)) (c : f d = (1,1,0))
    (h : ∀ j < d, Region n xs ys i (orient n i (f j))) :
    Leg n b xs ys i d (fun j => place n b i (f j)) := by
  refine ⟨⟨fun j hj k hk eq => r.simple _ hj _ hk (place_inj n b i eq),
    fun j hj => place_adj n b i (r.step j hj)⟩,?_,?_,fun j hj => ⟨_,h j hj,rfl⟩⟩
  · rw [a,place_first]
  rw [c,place_last b u v]

/-- The ordinary U-shaped extension of the first step. -/
def ladder (d j : ℕ) : Site :=
  if j < d/2 then (0,0,-(j:ℤ))
  else if j < d then (0,1,(j:ℤ)+1-d)
  else (1,1,0)

def ordinary (n : ℕ) (b : Bool) (i d : ℕ) : Line :=
  fun j => place n b i (ladder d j)

theorem ladder_run (e : d%2 = 0) : Run (ladder d) d := by
  constructor
  · intro j hj k hk
    unfold ladder
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro j hj
  unfold ladder
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

theorem ordinary_leg (b : Bool) (xs ys : Tags) (u : i+1 < n) (v : i ≠ top n)
    (m : 2 ≤ d) (e : d%2 = 0) :
    Leg n b xs ys i d (ordinary n b i d) := by
  apply Leg.of_local u v (ladder_run e)
  · simp [ladder,show 0 < d/2 by omega]
  · simp [ladder,show ¬ d < d/2 by omega]
  intro j hj
  left
  unfold Private Outer orient ladder row
  split_ifs <;> simp [X,Y,Z] <;> omega

theorem ordinary_direct (n : ℕ) (b : Bool) (i : ℕ) (m : 2 < d) :
    1 < d-1 ∧ Adj (ordinary n b i d 0) (ordinary n b i d (d-1)) := by
  refine ⟨by omega,place_adj _ _ _ ?_⟩
  have z : ladder d 0 = (0,0,0) := by simp [ladder,show 0 < d/2 by omega]
  have c : ladder d (d-1) = (0,1,0) := by
    simp [ladder,show ¬ d-1 < d/2 by omega,show d-1 < d by omega]
    omega
  rw [z,c]
  decide

end CubicHP.Ratio.Weave
