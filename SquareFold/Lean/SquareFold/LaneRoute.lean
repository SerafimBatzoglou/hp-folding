module

public import SquareFold.LanePath

/-! Check the opening, the outer cap and the contact target.
The last argument of the opening test is the first left rank repeated
one period later, supplied by the circular order calculation. -/
@[expose] public section
namespace SquareFold.Lane

namespace Single

def opening (c s l w u anchor : ℕ) : List ℕ → Result Bool
  | [] => ⟨false,0⟩
  | b::ys =>
    let a := first u
    let q := walk c s l w 0 a b true (tail u) ys
    ⟨decide (a ≠ 0) && decide (a < b) && decide (b < anchor) &&
      (hits c a ^^ hits c b) && q.ok, q.gain+(far l b anchor).toNat⟩

def score (d c s l w u v anchor : ℕ) :=
  opening c s l w u anchor (cut (d+1) v [])

def success (t : ℕ) (r : Result Bool) := r.ok && decide (t ≤ r.gain)

end Single

def opening (n c s l w u anchor : ℕ) : List ℕ → Result ℕ
  | [] => ⟨0,0⟩
  | b::ys =>
    let a := front n u
    let q := walk n c s l w 0 a b (ones n) (pop n u) ys
    ⟨nonzero n a &&& gt n b a &&& gt n anchor b &&&
      (hits n c a ^^^ hits n c b) &&& q.ok, q.gain+far n l b anchor⟩

def score (n d c s l w u v anchor : ℕ) :=
  opening n c s l w u anchor (cut n (d+1) v [])

def success (n t : ℕ) (r : Result ℕ) := r.ok &&& ge n r.gain (broadcast n t)

variable {n c s l w u v anchor : ℕ} {C S L W U V A : ℕ → ℕ}
  {ys : List ℕ} {Y : ℕ → List ℕ}

theorem opening_ok (hc : View n c C) (hs : View n s S) (hl : View n l L)
    (hw : View n w W) (hu : Narrow n u U) (ha : Narrow n anchor A)
    (hy : Rows n ys Y) (lim : ys.length ≤ 129) :
    Results n (opening n c s l w u anchor ys)
      (fun i => Single.opening (C i) (S i) (L i) (W i) (U i) (A i) (Y i)) := by
  cases hy with
  | nil => exact ⟨Flag.false_view n,View.zero n⟩
  | @cons b ys D Y hb h =>
    rw [List.length_cons] at lim
    have a := hu.front_ok
    have q := walk_ok hc hs hl hw 0 a hb (Flag.true_view _) hu.pop_ok h (by omega)
    have opp := (hits_ok hc a).bxor (hits_ok hc hb)
    have start := ((a.active.band (hb.later a)).band (ha.later hb)).band opp
    refine ⟨start.band q.ok,q.gain.plus (far_ok hl hb ha).view ?_⟩
    intro i _
    apply Nat.lt_of_le_of_lt (Nat.add_le_add (Single.walk_le _ _ _ _ _ _ _ _ _ _)
      (bit_cost _))
    rw [h.length]
    exact (show 3*ys.length+1 ≤ 385 by omega).trans_lt (by decide)

theorem score_ok {d : ℕ} (hd : d ≤ 128)
    (hc : View n c C) (hs : View n s S) (hl : View n l L) (hw : View n w W)
    (hu : Narrow n u U) (hv : Narrow n v V) (ha : Narrow n anchor A) :
    Results n (score n d c s l w u v anchor)
      (fun i => Single.score d (C i) (S i) (L i) (W i) (U i) (V i) (A i)) := by
  apply opening_ok hc hs hl hw hu ha (cut_rows _ hv .nil)
  rw [cut_length,List.length_nil]
  omega

theorem Single.cut_length (d v : ℕ) (ys : List ℕ) :
    (Single.cut d v ys).length = d+ys.length := by
  induction d generalizing v ys with
  | zero => simp [Single.cut]
  | succ d ih => rw [Single.cut,ih,List.length_cons]; omega

theorem Single.score_le (d c s l w u v anchor : ℕ) :
    (Single.score d c s l w u v anchor).gain ≤ 3*d+1 := by
  unfold Single.score
  have h := Single.cut_length (d+1) v []
  cases e : Single.cut (d+1) v [] with
  | nil => simp [Single.opening]
  | cons b ys =>
    rw [e,List.length_cons,List.length_nil] at h
    rw [Single.opening]
    apply Nat.le_trans (Nat.add_le_add (Single.walk_le _ _ _ _ _ _ _ _ _ _) (bit_cost _))
    omega

theorem success_ok {d t : ℕ} (hd : d ≤ 128) (ht : t ≤ T)
    (hc : View n c C) (hs : View n s S) (hl : View n l L) (hw : View n w W)
    (hu : Narrow n u U) (hv : Narrow n v V) (ha : Narrow n anchor A) :
    Flag n (success n t (score n d c s l w u v anchor))
      (fun i => Single.success t (Single.score d (C i) (S i) (L i) (W i) (U i) (V i) (A i))) := by
  have q := score_ok hd hc hs hl hw hu hv ha
  have small : 3*d+1 < T := (show 3*d+1 ≤ 385 by omega).trans_lt (by decide)
  exact q.ok.band (ge_flag q.gain (broadcast_view n (ht.trans_lt bank))
    (fun _ _ => (Single.score_le _ _ _ _ _ _ _ _).trans_lt small) (fun _ _ => ht))

end SquareFold.Lane
