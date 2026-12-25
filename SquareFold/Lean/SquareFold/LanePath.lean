module

public import SquareFold.LaneStep

/-! Zip two sets of ranks in opposite orders. The left mask determines how
many steps are active. Every remaining step has zero gain. -/
@[expose] public section
namespace SquareFold.Lane

structure Result (α : Type) where
  ok : α
  gain : ℕ

structure Results (n : ℕ) (v : Result ℕ) (p : ℕ → Result Bool) : Prop where
  ok : Flag n v.ok (fun i => (p i).ok)
  gain : View n v.gain (fun i => (p i).gain)

inductive Rows (n : ℕ) : List ℕ → (ℕ → List ℕ) → Prop where
  | nil : Rows n [] (fun _ => [])
  | cons {x l f g} : Narrow n x f → Rows n l g → Rows n (x::l) (fun i => f i::g i)

namespace Single

def cut : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,ys => ys
  | d+1,v,ys => cut d (tail v) (first v::ys)

def walk (c s l w : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → List ℕ → Result Bool
  | _,_,_,_,_,[] => ⟨true,0⟩
  | k,a,b,f,u,y::ys =>
    let x := first u
    let z := step c s l a b x y f (w.testBit k)
    let t := walk c s l w (k+1) x y z.fresh (tail u) ys
    ⟨z.ok && t.ok,z.gain+t.gain⟩

theorem walk_le (c s l w k a b u : ℕ) (f : Bool) (ys : List ℕ) :
    (walk c s l w k a b f u ys).gain ≤ 3*ys.length := by
  induction ys generalizing a b f k u with
  | nil => simp [walk]
  | cons y ys ih =>
    rw [walk,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm (3*_)]
    exact Nat.add_le_add (gain_le _ _ _ _ _ _ _ _ _) (ih _ _ _ _ _)

theorem walk_zero (c s l w k a b : ℕ) (f : Bool) (ys : List ℕ) :
    (walk c s l w k a b f 0 ys).gain = 0 := by
  induction ys generalizing a b f k with
  | nil => rfl
  | cons y ys ih =>
    simp only [walk,show first 0 = 0 by decide,show tail 0 = 0 by decide,idle,ih,Nat.zero_add]

end Single

def cut (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,ys => ys
  | d+1,v,ys => cut n d (pop n v) (front n v::ys)

def walk (n c s l w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Result ℕ
  | _,_,_,_,_,[] => ⟨ones n,0⟩
  | k,a,b,f,u,y::ys =>
    let x := front n u
    let z := step n c s l a b x y f (pick n w k)
    let t := walk n c s l w (k+1) x y z.fresh (pop n u) ys
    ⟨z.ok &&& t.ok,z.gain+t.gain⟩

variable {n c s l w a b f u v : ℕ} {C S L W A D U V : ℕ → ℕ} {F : ℕ → Bool}
  {ys : List ℕ} {Y : ℕ → List ℕ}

theorem cut_rows (d : ℕ) (p : Narrow n v V) (q : Rows n ys Y) :
    Rows n (cut n d v ys) (fun i => Single.cut d (V i) (Y i)) := by
  induction d generalizing v V ys Y with
  | zero => exact q
  | succ d ih => exact ih p.pop_ok (.cons p.front_ok q)

theorem cut_length (d : ℕ) (v : ℕ) (ys : List ℕ) :
    (cut n d v ys).length = d+ys.length := by
  induction d generalizing v ys with
  | zero => simp [cut]
  | succ d ih => rw [cut,ih,List.length_cons]; omega

theorem Rows.length (p : Rows n ys Y) (i : ℕ) : (Y i).length = ys.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem walk_ok (hc : View n c C) (hs : View n s S) (hl : View n l L) (hw : View n w W)
    (k : ℕ) (ha : Narrow n a A) (hb : Narrow n b D) (hf : Flag n f F)
    (hu : Narrow n u U) (hy : Rows n ys Y) (lim : k+ys.length ≤ 128) :
    Results n (walk n c s l w k a b f u ys)
      (fun i => Single.walk (C i) (S i) (L i) (W i) k (A i) (D i) (F i) (U i) (Y i)) := by
  induction hy generalizing a b f u A D F U k with
  | nil => exact ⟨Flag.true_view n,View.zero n⟩
  | @cons y ys Z Y p q ih =>
    rw [List.length_cons] at lim
    have z := step_ok hc hs hl ha hb hu.front_ok p hf (Flag.bit hw (show k < 128 by omega))
    have t := ih (k+1) hu.front_ok p z.fresh hu.pop_ok (by omega)
    refine ⟨z.ok.band t.ok,z.gain.plus t.gain ?_⟩
    intro i _
    apply Nat.lt_of_le_of_lt (Nat.add_le_add (Single.gain_le _ _ _ _ _ _ _ _ _)
      (Single.walk_le _ _ _ _ _ _ _ _ _ _))
    rw [q.length]
    exact (show 3+3*ys.length ≤ 3*128 by omega).trans_lt (by decide)

end SquareFold.Lane
