module

public import HP3D.WideLinear

/-! Integer menu for the twelve variable depths. A placement may be omitted for zero. All coefficients are in 131072nds of a contact. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Depth

structure Key where
  k : ℕ
  l : ℕ
  p : ℕ
  s : ℕ
  v : ℕ
  deriving Repr, DecidableEq

def keys : List Key := [
  ⟨4,7,3,2,0⟩, ⟨5,14,3,8,3⟩, ⟨7,14,3,6,6⟩, ⟨10,9,9,4,4⟩,
  ⟨11,14,9,4,4⟩, ⟨12,21,5,4,4⟩, ⟨17,1,37,0,0⟩, ⟨17,56,2,0,0⟩,
  ⟨18,56,10,0,0⟩, ⟨19,26,26,0,0⟩, ⟨20,28,32,0,0⟩, ⟨20,29,32,0,0⟩]

def key (i : ℕ) := keys[i]?.getD ⟨4,7,3,2,0⟩

namespace Key

def penalty (t : Key) := 16*t.l*t.l + 15*t.p*t.p + 16*t.s*t.s + 24*t.v*t.v
def slope (t : Key) := (10*t.k-3)*65536 - t.penalty
def unit (t : Key) := t.slope/t.k
def rise (t : Key) := 393216 + 3840*t.p - 1024*t.l

def checks (t : Key) := decide (3 ≤ t.k ∧ t.k ≤ 20 ∧
    4*t.l + 3*t.p ≤ 256 ∧ t.penalty < (10*t.k-3)*65536 ∧
    1024*t.l ≤ 393216 + 3840*t.p ∧ t.rise ≤ t.unit)

theorem tested : keys.all checks = true := by decide +kernel

theorem data {t : Key} (h : t ∈ keys) :
    3 ≤ t.k ∧ t.k ≤ 20 ∧ 4*t.l + 3*t.p ≤ 256 ∧ t.penalty < (10*t.k-3)*65536 ∧
    1024*t.l ≤ 393216 + 3840*t.p ∧ t.rise ≤ t.unit :=
  of_decide_eq_true (List.all_eq_true.mp tested t h)

end Key

theorem member (i : ℕ) : key i ∈ keys := by
  unfold key
  cases h : keys[i]? with
  | none => exact (by decide : (⟨4,7,3,2,0⟩ : Key) ∈ keys)
  | some t => exact List.mem_of_getElem? h

structure Choice where
  n : ℕ
  q : ℕ
  e : ℕ
  a : ℕ
  c : ℕ
  deriving Repr, DecidableEq

def credit (t : Key) (w : Choice) : ℤ :=
  (t.slope:ℤ)*w.n +
  131072*(1 - 8*(w.q:ℤ) + ((w.q-1:ℕ):ℤ) - 11*w.e + ((2*w.e-3:ℕ):ℤ) +
    ((2*w.a-1:ℕ):ℤ) + (if w.q = w.n then 1 else 0) - (if w.q = 0 then 1 else 0) +
    w.a + w.c) +
  1024*t.l*(4*(w.q:ℤ)-w.a-w.c) + 3840*t.p*((w.a:ℤ)+w.c) +
  4096*t.s*min w.e 2 + 6144*t.v*min 2 (w.e-2)

def floors (k m : ℕ) := [2*(m/(2*k)), 2*((m+2*k-1)/(2*k)),
  if (m/k)%2 = 1 then m/k else 0,
  if ((m+k-1)/k)%2 = 1 then (m+k-1)/k else 0]

def attempt (k m n q : ℕ) : Option Choice :=
  let e := n*k-m-q
  let a := min (m-n*k) (2*((n-2)/2))
  if n < 2 || k < e + (if q = 0 then 0 else 1) || (0 < e && n == 3)
  then none
  else some ⟨n,q,e,a,if n*k-q-e+a < m then 1 else 0⟩

def options (k m : ℕ) : List Choice :=
  (floors k m).flatMap fun n =>
    [0,min n (n*k-m)].filterMap fun q => attempt k m n q

def bestFor (t : Key) : List Choice → ℕ
  | [] => 0
  | w::l => max (credit t w).toNat (bestFor t l)

def best (t : Key) (m : ℕ) := bestFor t (options t.k m)

theorem attainable (t : Key) (l : List Choice) :
    bestFor t l = 0 ∨ ∃ w ∈ l, credit t w = bestFor t l := by
  induction l with
  | nil => exact .inl rfl
  | cons w l ih =>
    rw [bestFor]
    by_cases a : bestFor t l < (credit t w).toNat
    · right
      exact ⟨w,List.mem_cons_self,by omega⟩
    rw [max_eq_right (by omega)]
    rcases ih with h|⟨q,h,e⟩
    · exact .inl h
    exact .inr ⟨q,List.mem_cons_of_mem _ h,e⟩

theorem available {t : Key} {w : Choice} {l : List Choice} (h : w ∈ l) :
    credit t w ≤ bestFor t l := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    rw [bestFor]
    rcases List.mem_cons.mp h with rfl|a
    · omega
    have := ih a
    omega

end Depth

end
end HP3D.Profile.Runs
