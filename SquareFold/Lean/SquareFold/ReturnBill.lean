module

public import SquareFold.ReturnCharge
public import SquareFold.SiteComplete

/-! Apply the marked return rule at each successive pair.
The cut can also start or end in a block with no neighbor. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units
variable {s t : Finset ℤ} {w : Word} {b : Board w} {start k : ℤ} {q : ℤ × ℤ}
  {post : ℤ × ℤ → ℤ}

theorem return_trace (f : Frame s t b.n b.hit) (a : FirstBack b s t k start)
    (g : ∀ p, Belongs s t k p → AfterBack b s t k p (post p))
    (U : Finset (ℤ × ℤ)) (h : Prefix s t k U q) :
    Return b s t k q (start+∑ p ∈ U.erase q, account true s t post p) := by
  induction U using Finset.strongInductionOn generalizing q with
  | _ U ih =>
    by_cases e : (U.erase q).Nonempty
    · obtain ⟨p,u,c⟩ := h.peel f e
      have prev := ih _ (Finset.erase_ssubset h.mem) u
      have r := prev.pay f u.last (u.last.room h.last f c.lt)
      have z := (g _ u.last).1 q c _ r
      rw [← Finset.sum_erase_add _ _ u.mem,account,← add_assoc,← add_assoc]
      exact z
    have d := Finset.not_nonempty_iff_eq_empty.mp e
    rw [d,Finset.sum_empty,add_zero]
    exact a.2 q h.last (h.first d)

theorem return_total (f : Frame s t b.n b.hit) (a : FirstBack b s t k start)
    (g : ∀ p, Belongs s t k p → AfterBack b s t k p (post p))
    (high : 5 < total true s t k start post) :
    Earned b (total true s t k start post) := by
  unfold total at *
  by_cases e : (fiber s t k).Nonempty
  · obtain ⟨q,h,_⟩ := Prefix.full e
    have z := return_trace f a g _ h
    rw [← Finset.sum_erase_add _ _ h.mem,account,← add_assoc,← add_assoc] at high ⊢
    exact (g _ h.last).2 h.last _ z high
  have d := Finset.not_nonempty_iff_eq_empty.mp e
  rw [d,Finset.sum_empty,add_zero] at high ⊢
  exact a.1 d high

theorem Frame.improved (f : Frame s t b.n b.hit)
    (high : 5 < Cuts.bill (heads s) (reflect (-1) (heads t)) (price true s t) (improved s t) k) :
    Earned b (Cuts.bill (heads s) (reflect (-1) (heads t)) (price true s t) (improved s t) k) := by
  rw [billing] at high ⊢
  have r := f.routing (b := b)
  refine return_total f ?_ (fun _ i => r.after f i) high
  by_cases e : (transfers (heads s) (reflect (-1) (heads t)) k).Nonempty
  · obtain ⟨p,h⟩ := e
    obtain ⟨a,c,i,u⟩ := transferred h
    rw [single f.apart h,← u]
    exact r.opening f a c i
  rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty]
  exact no_first f

def ReturnPrice (rev : Bool) (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ k ∈ Cuts.cuts (armA rev s) (armB rev t),
    Cuts.bill (armA rev s) (armB rev t) (tableBase rev s t true)
      (improved (X rev s) (Y rev t)) k ≤ 2*v+1

theorem return_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, ReturnPrice rev (arms w c).1 (arms w c).2 (score c f) := by
  let s := (arms w c).1
  let t := (arms w c).2
  let choices := Cuts.cuts (armA rev s) (armB rev t)
  let val := Cuts.bill (armA rev s) (armB rev t) (tableBase rev s t true)
    (improved (X rev s) (Y rev t))
  by_cases yes : choices.Nonempty
  · obtain ⟨i,_,best⟩ := Finset.exists_max_image choices val yes
    have top : ∃ f : Fold w, val i ≤ 2*score c f+1 := by
      by_cases high : 5 < val i
      · obtain ⟨f,q⟩ := Frame.improved (b := board rev (selected w c)) (k := i)
          (selected_frame w c rev) high
        exact ⟨Drawing.restoreWalk rev f,by rwa [score,Drawing.restore_paid]⟩
      exact ⟨line w,by unfold score; omega⟩
    obtain ⟨f,hf⟩ := top
    exact ⟨f,fun k h => (best k h).trans hf⟩
  exact ⟨line w,fun k h => (yes ⟨k,h⟩).elim⟩

end SquareFold.Sites
