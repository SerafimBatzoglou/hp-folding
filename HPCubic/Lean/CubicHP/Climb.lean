module

public import CubicHP.HookTime

/-! RAISED, in canonical coordinates. Each level has a corner ray
and an anchor ray. Level zero includes the initial climb from the
center on the outgoing arm. The other arm starts at depth one. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

def ray (back corner : Bool) (k z : ℕ) : Site :=
  if corner then
    if back then (1-(k:ℤ),(k:ℤ)+2,-(z:ℤ)) else (-(k:ℤ),k,-(z:ℤ))
  else (-(k:ℤ),(k:ℤ)+(if back then 2 else 1),-(z:ℤ))

def anchor (b : Bool) (k : ℕ) := ray b false k 1

variable {b c b' c' : Bool} {i j k l m n z t u : ℕ} {a : ℕ → ℕ}

theorem ray_unique (e : ray b c i z = ray b' c' j t) :
    b = b' ∧ c = c' ∧ i = j ∧ z = t := by
  cases b <;> cases b' <;> cases c <;> cases c' <;>
    simp [ray] at e ⊢ <;> omega

theorem ray_inside (x : b → c → 0 < k) :
    Home (ray b c k z) ∨ Outside false false false (ray b c k z) := by
  by_cases h : k = 0 ∧ b = false
  · obtain ⟨rfl,rfl⟩ := h
    left
    cases c <;> simp [Home,ray,X,Y,Z]
  right
  cases b <;> cases c <;> constructor <;>
    simp [ray,X,Y,Z,baseSum] at * <;> omega

theorem ray_z (b c : Bool) (k z : ℕ) : Z (ray b c k z) = -(z:ℤ) := by
  cases b <;> cases c <;> rfl

theorem across (a : i = j ∨ i = j+1) : Adj (anchor false i) (anchor true j) := by
  simp [anchor,ray,Adj,dirs,Prod.mk_sub_mk]
  omega

theorem bend (b : Bool) (k : ℕ) : Adj (anchor b k) (ray b true (k+1) 1) := by
  cases b <;> simp [anchor,ray,Adj,dirs,Prod.mk_sub_mk]
  rfl

theorem cross (b : Bool) (k z : ℕ) : Adj (ray b true k z) (ray b false k z) := by
  cases b <;> simp [ray,Adj,dirs,Prod.mk_sub_mk]
  exact .inr (.inl ⟨by omega,rfl⟩)

theorem along (b c : Bool) (k z : ℕ) : Adj (ray b c k z) (ray b c k (z+1)) := by
  cases b <;> cases c <;> simp [ray,Adj,dirs,Prod.mk_sub_mk]

/-- a k is the time of anchor k, in increasing spatial order.
The back arm has its own clock starting at the ultimate exit. -/
structure Rhythm (b : Bool) (a : ℕ → ℕ) (n : ℕ) : Prop where
  start : if b then a 0 = 0 else 0 < a 0
  even : ∀ i ≤ n, a i % 2 = 0
  strict : ∀ i j, i < j → j ≤ n → a i < a j

def level (a : ℕ → ℕ) (n j : ℕ) :=
  ((Finset.range (n+1)).filter fun k => a k < j).card

def previous (a : ℕ → ℕ) (k : ℕ) := if k = 0 then 0 else a (k-1)

def atBend (b : Bool) (a : ℕ → ℕ) (k j : ℕ) :=
  (b = false ∨ 0 < k) ∧ 2*j ≤ previous a k + a k

instance (b : Bool) (a : ℕ → ℕ) (k j : ℕ) : Decidable (atBend b a k j) := by
  unfold atBend; infer_instance

def climbAt (b : Bool) (a : ℕ → ℕ) (k j : ℕ) :=
  if atBend b a k j then ray b true k (j-previous a k)
  else ray b false k (a k+1-j)

def climb (b : Bool) (a : ℕ → ℕ) (n : ℕ) : Line :=
  fun j => climbAt b a (level a n j) j

namespace Rhythm
variable (r : Rhythm b a n)
include r

theorem mono (e : i ≤ j) (l : j ≤ n) : a i ≤ a j := by
  rcases e.eq_or_lt with rfl|u
  · exact le_rfl
  exact (r.strict _ _ u l).le

theorem found (l : j ≤ a n) : level a n j ≤ n ∧ j ≤ a (level a n j) ∧
    (0 < level a n j → a (level a n j-1) < j) := by
  let p := fun k => j ≤ a k
  have e : ∃ k, p k := ⟨n,l⟩
  let k := Nat.find e
  have u : k ≤ n := Nat.find_min' e l
  have t : j ≤ a k := Nat.find_spec e
  have q (i) (v : i < k) : a i < j := lt_of_not_ge (Nat.find_min e v)
  have f : (Finset.range (n+1)).filter (fun i => a i < j) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hi,bad⟩
      exact lt_of_not_ge fun z => bad.not_ge (t.trans (r.mono z (by omega)))
    exact fun v => ⟨by omega,q _ v⟩
  rw [level,f,Finset.card_range]
  exact ⟨u,t,fun h => q _ (by omega)⟩

theorem atLevel (l : k ≤ n) (u : j ≤ a k) (v : 0 < k → a (k-1) < j) :
    level a n j = k := by
  obtain ⟨w,h,f⟩ := r.found (u.trans (r.mono l le_rfl))
  rcases lt_trichotomy (level a n j) k with e|e|e
  · have := r.mono (show level a n j ≤ k-1 by omega) (by omega)
    have := v (by omega)
    omega
  · exact e
  have := r.mono (show k ≤ level a n j - 1 by omega) (by omega)
  have := f (by omega)
  omega

theorem gap (l : k ≤ n) (x : b = false ∨ 0 < k) :
    previous a k + 2 ≤ a k ∧ previous a k % 2 = 0 := by
  have := r.even k l
  rw [previous]
  split
  · have z := r.start
    subst k
    split at z <;> simp_all
    omega
  have := r.strict (k-1) k (by omega) l
  have := r.even (k-1) (by omega)
  omega

theorem at_anchor (l : k ≤ n) : climb b a n (a k) = anchor b k := by
  have w : ¬atBend b a k (a k) := by
    rintro ⟨x,e⟩
    have := r.gap l x
    omega
  rw [climb,r.atLevel l le_rfl (fun _ => r.strict _ _ (by omega) l),
    climbAt,ite_eq_right w,Nat.add_sub_cancel_left]
  rfl

theorem after_anchor (l : k < n) : climb b a n (a k+1) = ray b true (k+1) 1 := by
  have e : previous a (k+1) = a k := by simp [previous]
  have t := (r.gap (k := k+1) l (.inr (by omega))).1
  rw [e] at t
  rw [climb,r.atLevel (k := k+1) l (by omega) (by simp),climbAt,
    ite_eq_left ⟨.inr (by omega),by rw [e]; omega⟩,e,Nat.add_sub_cancel_left]

end Rhythm
end CubicHP.Ratio.Single
