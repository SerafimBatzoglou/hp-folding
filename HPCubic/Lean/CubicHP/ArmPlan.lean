module

public import CubicHP.ArmOffers

/-! The exact marker list returned by every small decision, including
its incoming slot if there is a loan. Carry both nominal contact
credits and the number of secondary witnesses needed for trimming. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Arm

structure Yield (s sites secondaries kept pay : ℕ) (xs : Tags) : Prop where
  ready : Ready s xs
  size : xs.length = kept
  charge : 3*sites + pay = 3*kept + 2*total Tag.net xs
  witnesses : total Tag.need xs ≤ secondaries

variable {s u b a k v c d i w : ℕ} {xs ys : Tags}

theorem Yield.append (x : Yield s b a k v xs) (y : Yield u c d i w ys)
    (ph : u%4 = (s+k)%4) : Yield s (b+c) (a+d) (k+i) (v+w) (xs++ys) := by
  obtain ⟨f,h,e,p⟩ := x
  obtain ⟨g,l,q,r⟩ := y
  refine ⟨f.append g (by omega),by simp [h,l],?_,?_⟩ <;> rw [total_append] <;> omega

theorem Yield.phase (x : Yield s b a k v xs) (h : s%4 = u%4) :
    Yield u b a k v xs := ⟨x.ready.phase h,x.size,x.charge,x.witnesses⟩

end Arm

namespace LocalPlan
open Arm

def plainTag (r : Row) (i : ℕ) : Tag := .quiet (decide (r.direct i))

def Action.tags (r : Row) (i : ℕ) : Action → Tags
  | .ordinary => [plainTag r i]
  | .branch k _ h =>
      if k = .spare then [plainTag r i,plainTag r (i+1),k.tag h]
      else [plainTag r i,k.tag h]

def tags (r : Row) (i : ℕ) : Plan → Tags
  | [] => []
  | x::xs => x.tags r i ++ tags r (i+x.width) xs

variable {r : Row} {i s n m : ℕ} {x : Action} {xs : Plan}

theorem plain_pay (r : Row) (i : ℕ) :
    2*(plainTag r i).net = directPay r i := by
  simp [plainTag,Tag.net,Tag.fee,Tag.credit,directPay]

theorem plain_cost (g : Input r) (l : i < r.len) :
    r.mass i + (plainTag r i).need ≤ r.mass (i+1) := by
  have := g.mono (show i ≤ i+1 by omega) l
  by_cases e : r.direct i
  · have := g.direct l e
    simp [plainTag,Tag.need,Tag.credit,e]
    omega
  simp [plainTag,Tag.need,Tag.credit,e]
  omega

theorem Maximal.head (a : Maximal r i s n (x::xs)) (b : Allowed r i s n (x::xs))
    (g : Input r) (l : i+n ≤ r.len) :
    Yield s x.width (r.mass (i+x.width)-r.mass i) x.kept (x.gain r i) (x.tags r i) := by
  have w := b.2.1
  cases x with
  | ordinary =>
    simp only [Action.width,Action.tags,Action.kept,Action.gain] at w ⊢
    have := plain_cost g (show i < r.len by omega)
    exact ⟨Ready.quiet s _,rfl,by simp [Arm.total,plain_pay],
      by simp only [Arm.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega⟩
  | branch k q h =>
    have f := b.1
    have e := f.2.2.2.1
    have z := k.ready f.2.2.2.2 e (a.bound b g l)
    have t := Kind.cost g f.2.2.2.2 f.2.1 (by
      have := k.bounds
      simp only [Action.width] at w
      omega)
    have pay := Kind.even k h
    have first := plain_pay r i
    have next := plain_pay r (i+1)
    have := k.bounds
    simp only [Action.width] at w
    have u := plain_cost g (show i < r.len by omega)
    have v := plain_cost g (show i+1 < r.len by omega)
    rw [show i+1+1 = i+2 by omega] at v
    simp only [Action.tags,Action.kept,Action.width,Action.gain]
    by_cases d : k = .spare
    · subst k
      simp only [Kind.kept,Nat.reduceSub,↓reduceIte] at z t ⊢
      refine ⟨Ready.three _ _ z,rfl,?_,?_⟩
      · simp only [Arm.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · rw [show i+2+1+q = i+(3+q) by omega] at t
        simp only [Arm.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
    · obtain ⟨p,eq⟩ := k.one_reserve h d
      simp only [eq,Nat.reduceSub,d,↓reduceIte] at z t ⊢
      refine ⟨Ready.two _ z p,rfl,?_,?_⟩
      · simp only [Arm.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · rw [show i+1+1+q = i+(2+q) by omega] at t
        simp only [Arm.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega

theorem Maximal.yields (a : Maximal r i s n xs) (b : Allowed r i s n xs)
    (g : Input r) (l : i+n ≤ r.len) :
    Yield s n (r.mass (i+n)-r.mass i) (emitted xs) (value r i xs) (tags r i xs) := by
  induction xs generalizing i s n with
  | nil =>
    have z : n = 0 := b
    exact ⟨Ready.nil _,rfl,by simp [z,value,emitted,tags,Arm.total],
      by simp [tags,Arm.total]⟩
  | cons x xs ih =>
    have w := b.2.1
    have next := ih (a.rest b) b.2.2 (by omega)
    have both := (a.head b g l).append next (by omega)
    have := g.mono (show i ≤ i+x.width by omega) (by omega)
    have := g.mono (show i+x.width ≤ i+n by omega) l
    rw [show i+x.width+(n-x.width) = i+n by omega,
      show x.width+(n-x.width) = n by omega,
      show r.mass (i+x.width)-r.mass i + (r.mass (i+n)-r.mass (i+x.width)) =
        r.mass (i+n)-r.mass i by omega] at both
    exact both

noncomputable section
open Suffix

theorem Small.yields {p : ℕ → Prop} {j b : ℕ} (a : Small p j n b)
    (time : ℕ → ℕ) (s : Fin 4) :
    let r := row p time j n b
    let xs := select (r,s)
    Yield s.val (sites p j n + b) (targets p j n) (emitted xs) (value r 0 xs) (tags r 0 xs) := by
  let r := row p time j n b
  have y := (best_max r 0 s.val r.len).yields (optimized _ _ _ _) (a.input time) (by omega)
  have e : r.mass r.len = targets p j n := by
    unfold r; rw [a.len,a.finish]
  have z : r.mass 0 = 0 := a.start time (by omega)
  rw [Nat.zero_add,e,z,Nat.sub_zero] at y
  have f : r.len = sites p j n+b := a.len time
  exact f ▸ y

end
end LocalPlan
end CubicHP.Ratio
