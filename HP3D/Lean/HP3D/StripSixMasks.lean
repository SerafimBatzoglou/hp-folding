module

public import HP3D.StripSixClasses

/-! Check submask closure against the actual catalogue of typed paths. A one in a template allows either gap flag. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

def below : Flags → Flags → Bool
  | [], [] => true
  | x::f, y::t => (!x || y) && below f t
  | _, _ => false

variable {f t u : Flags}

theorem below_self (f : Flags) : below f f := by
  induction f with
  | nil => rfl
  | cons x f ih => cases x <;> simp [below,ih]

theorem below_length (h : below f t) : f.length=t.length := by
  induction f generalizing t with
  | nil => cases t <;> simp [below] at *
  | cons x f ih =>
    cases t with
    | nil => contradiction
    | cons y t => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

theorem below_app (h : below f t) (a : Flags) : below (f++a) (t++a) := by
  induction f generalizing t with
  | nil =>
    cases t with
    | nil => exact below_self _
    | cons => contradiction
  | cons x f ih =>
    cases t with
    | nil => contradiction
    | cons y t =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨p,ih q⟩

theorem below_parts (h : below f t) (n : ℕ) :
    below (f.take n) (t.take n) ∧ below (f.drop n) (t.drop n) := by
  induction n generalizing f t with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    cases f with
    | nil =>
      cases t with
      | nil => exact ⟨rfl,rfl⟩
      | cons => contradiction
    | cons x f =>
      cases t with
      | nil => contradiction
      | cons y t =>
        obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
        have a := ih q
        exact ⟨Bool.and_eq_true_iff.mpr ⟨p,a.1⟩,a.2⟩

def fits : ℕ → Flags → Bool
  | _, [] => true
  | m, x::f => (!x || m.testBit 0) && fits (m/2) f

theorem fits_down {m : ℕ} (a : fits m t) (h : below f t) : fits m f := by
  induction f generalizing t m with
  | nil => rfl
  | cons x f ih =>
    cases t with
    | nil => contradiction
    | cons y t =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
      refine Bool.and_eq_true_iff.mpr ⟨?_,ih c q⟩
      cases x <;> cases y <;> simp_all

def tests : ℕ → ℕ → List Flags
  | 0, _ => [[]]
  | n+1, m =>
    let a := tests n (m/2)
    a.map (false :: ·) ++ if m.testBit 0 then a.map (true :: ·) else []

theorem included {m : ℕ} (h : fits m f) : f ∈ tests f.length m := by
  induction f generalizing m with
  | nil => simp [tests]
  | cons x f ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons,tests]
    have e := ih b
    cases x with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,e,rfl⟩)
    | true =>
      simp only [Bool.not_true,Bool.false_or] at a
      rw [ite_eq_left a]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩)

def allows : ℕ → Flags → Bool
  | _, [] => true
  | d, x::f => permits (d%4096) [x] && allows (d/4096) f

theorem quoted {d : ℕ} (h : allows d f) : Quote f.length d f 0 := by
  induction f generalizing d with
  | nil => exact .nil
  | cons x f ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have r : bid (d%4096) [x] = 0 := by cases x <;> simp [bid,premium,plainCost]
    have v := Quote.cons (a:=[x]) (by simp) a (ih b)
    rw [r] at v
    exact v

def supported (i n m : ℕ) : Bool :=
  decide ((entry i).count=n) && (tests n m).all fun v => (table i).any fun d => allows d v

theorem support {i n m : ℕ} (h : supported i n m) (e : f.length=n) (g : fits m f) :
    available i f 0 := by
  rw [supported,Bool.and_eq_true,decide_eq_true_eq] at h
  subst n
  obtain ⟨d,a,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 f (included g))
  exact ⟨d,a,h.1.symm ▸ quoted b⟩

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
