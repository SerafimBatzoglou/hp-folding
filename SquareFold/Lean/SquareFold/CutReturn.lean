module

public import SquareFold.CutSlots
public import SquareFold.ReturnBill

/-! Strengthening of ReturnEnd, ReturnPair, ReturnCharge, ReturnBill with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Sites
open SquareHP SquareFold.Units Drawing
open Drawing.Opening (loss)
open Replay (Event translate dues assigned)

def SlimEarned {w : Word} (b : Board w) (H : ℤ) :=
  ∃ f : Slim w, H ≤ 2*max 2 (SquareFold.paid f b.sites:ℤ)+1

variable {w : Word} {b : Board w} {s t X Y : Finset ℤ} {a c x y u v H K : ℤ}
  {p : ℕ}

theorem SlimEarned.reduce (e : SlimEarned b H) (le : K ≤ H) : SlimEarned b K := by
  obtain ⟨f,r⟩ := e
  exact ⟨f,le.trans r⟩

theorem SlimEarned.feed {fs : List Replay.Feed} {C : ℤ} {W : ℤ → Prop}
    (l : Layout b.sites K fs C W) (ok : Replay.Legal true fs p)
    (paid : H ≤ Replay.total fs+K-loss C) : SlimEarned b H := by
  obtain ⟨r,z,lo⟩ := Replay.closed true ok
  obtain ⟨f,k⟩ := l.paid_up ok z
  change -1 ≤ r.value at lo
  exact ⟨f,by omega⟩

theorem Ended.extra_up (e : Ended b true X Y H) : SlimEarned b (H+1) := by
  obtain ⟨_,_,_,_,_,_,p,mode,_,_,_,_,s,l,a,_⟩ := e
  have h := s.total_price
  have : Replay.reserve true p = 2 := by rcases mode with rfl|rfl <;> rfl
  exact SlimEarned.feed l s.legal (by omega)

theorem History.finishExtra_up {z : Event} (h : History b true p u v c) (pv : p=1 ∨ p=2)
    (ok : Replay.admissible true p z)
    (a : Chain (side p (translate true p z) (translate true p z).a) (x-u) (b.after u))
    (r : Chain (side p (translate true p z) (translate true p z).b) (y-v)
      (fun i => b.right (v+i)))
    (room : 0 < gap x y)
    (bill : H ≤ c + 2 + (translate true p z).price - loss (gap x y)) :
    SlimEarned b H := by
  obtain ⟨es,fs,D,J,s,l,cost,_⟩ := h
  have id : p = Drawing.mode fs := by cases s <;> rfl
  have feed : FeedStep (Drawing.mode fs) (translate true p z) (gap u v) (x-u) (y-v) (b.after u) := by
    rw [← id]
    refine ⟨by omega,a,?_,by unfold gap at *; omega⟩
    simpa only [side,b.opposite] using r
  have layout := l.next feed
  rw [show gap u v-(x-u)-(y-v)=gap x y by unfold gap; omega] at layout
  apply SlimEarned.feed layout (s.step ok).legal
  have cap := s.total_price
  have : Replay.reserve true p = 2 := by rcases pv with rfl|rfl <;> rfl
  rw [show Replay.total (translate true p z :: fs) = _ + Replay.total fs from rfl]
  unfold loss at *
  split_ifs at * <;> omega

theorem Match.lastExtra_up (h : Match b s t a c x y) (prev : History b true p u v H)
    (pv : p=1 ∨ p=2) (l : b.hit u) (r : b.right v)
    (et : Entry s a x u p) (ft : Entry t c y v p) (bad : overlap s t a c) :
    SlimEarned b (H+1+assigned true s t a c) := by
  let i := Tag.code s t a
  let j := Tag.code t s c
  obtain ⟨a₀,b₀⟩ := last_rule (by omega : p ≤ 2) i j
  have k := Replay.terminal_payment (m := p) bad
  have eq : loss (gap x y) = if a+c= -2 then 2 else 0 := by
    unfold loss
    simp only [h.unit]
  apply prev.finishExtra_up (z := .last i j) pv ⟨by omega,rfl,by omega⟩ _ _ h.pos
  · have val : (translate true p (.last i j)).price = 3 := by rcases pv with rfl|rfl <;> rfl
    rw [k,dues,val,eq]
    have := (Replay.tag_bound (Tag.code s t a) (Tag.code t s c)).2
    omega
  · rw [a₀]
    exact h.left.last_chain l et
  rw [b₀]
  exact h.right.last_chain r ft

end SquareFold.Sites

namespace SquareFold.Sites
open SquareHP SquareFold.Units Drawing
open Drawing.Opening (loss)
open Replay (Event translate dues assigned)
variable {w : Word} {b : Board w} {s t X Y : Finset ℤ} {a c x y u v H k : ℤ}
  {p : ℕ} {q : ℤ × ℤ}

theorem Return.close_up (h : Return b s t k q H) (f : Frame s t b.n b.hit)
    (j : Belongs s t k q) (high : 5 < H+price true s t q) :
    SlimEarned b (H+price true s t q) := by
  by_cases no : ¬ overlap s t q.1 (-1-q.2)
  · obtain ⟨z⟩ := History.place (h.pay f j no)
    exact z.fold_up
  cases h with
  | plain a =>
    obtain ⟨z⟩ := a.close f j high
    exact z.fold_up
  | extra g v l r e d _ => exact (j.draw f).lastExtra_up g v l r e d (not_not.mp no)

end SquareFold.Sites

namespace SquareFold.Sites
open SquareHP SquareFold.Units
open Replay (blockCost)
open scoped Classical
variable {s t : Finset ℤ} {w : Word} {b : Board w} {n k H : ℤ} {p q : ℤ × ℤ}
  {X Y : Finset ℤ}

def SlimFirstBack (b : Board w) (s t : Finset ℤ) (k start : ℤ) : Prop :=
  (fiber s t k = ∅ → 5 < start → SlimEarned b start) ∧
    ∀ q, Belongs s t k q → Earliest s t k q → Return b s t k q start

def SlimAfterBack (b : Board w) (s t : Finset ℤ) (k : ℤ) (p : ℤ × ℤ) (amount : ℤ) : Prop :=
  (∀ q, Adjacent s t k p q → ∀ H, Done b true s t k p H →
    Return b s t k q (H+amount)) ∧
  (Belongs s t k p → ∀ H, Return b s t k p H →
    5 < H+price true s t p+amount → SlimEarned b (H+price true s t p+amount))

theorem no_first_up (f : Frame s t b.n b.hit) : SlimFirstBack b s t k 0 :=
  ⟨by intro _ h; omega,fun _ i a => .plain (.start ((i.opens f).mpr a))⟩

theorem no_after_up (f : Frame s t b.n b.hit) : SlimAfterBack b s t k p 0 := by
  constructor
  · intro q a H h
    rw [add_zero]
    exact .plain (a.direct f h)
  intro i H h
  rw [add_zero]
  exact h.close_up f i

theorem Routing.opening_up (r : Routing b s t) (f : Frame s t b.n b.hit)
    (i : p.1 ∈ heads s) (j : p.2 ∈ reflect (-1) (heads t))
    (move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p) :
    SlimFirstBack b s t (Cuts.destination (heads s) (reflect (-1) (heads t)) p)
      (improved s t p) := by
  unfold improved
  split
  · exact no_first_up f
  rename_i a
  obtain ⟨U,V,h,z,front⟩ := r.moved p i j move (Nat.pos_of_ne_zero a)
  rw [z]
  exact ⟨fun _ _ => (h.beginBlock true).extra_up.reduce (by have := saving_le s t p; omega),
    fun q v e => (h.beginBlock true).back (front q v e) ((transfer f i j move).nextY f v e)⟩

theorem Routing.after_up (r : Routing b s t) (f : Frame s t b.n b.hit)
    (i : Belongs s t k p) :
    SlimAfterBack b s t k p (keep (heads s) (reflect (-1) (heads t)) (Sites.improved s t) p) := by
  unfold keep
  split
  · exact no_after_up f
  rename_i stay
  unfold improved
  split
  · exact no_after_up f
  rename_i a
  obtain ⟨U,V,h,z,g,adj⟩ := r.kept k p i stay (Nat.pos_of_ne_zero a)
  rw [z]
  constructor
  · intro q d H prev
    rw [← add_assoc]
    exact (h.after f i prev g.1 g.2).back (adj q d) (d.nextY f)
  intro _ H hist _
  have prev := hist.pay f i (g.room f i h)
  exact (h.after f i prev g.1 g.2).extra_up.reduce (by have := saving_le s t p; omega)

end SquareFold.Sites

namespace SquareFold.Sites
open SquareHP SquareFold.Units
variable {s t : Finset ℤ} {w : Word} {b : Board w} {start k : ℤ} {q : ℤ × ℤ}
  {post : ℤ × ℤ → ℤ}

theorem return_trace_up (f : Frame s t b.n b.hit) (a : SlimFirstBack b s t k start)
    (g : ∀ p, Belongs s t k p → SlimAfterBack b s t k p (post p))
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

theorem return_total_up (f : Frame s t b.n b.hit) (a : SlimFirstBack b s t k start)
    (g : ∀ p, Belongs s t k p → SlimAfterBack b s t k p (post p))
    (high : 5 < total true s t k start post) :
    SlimEarned b (total true s t k start post) := by
  unfold total at *
  by_cases e : (fiber s t k).Nonempty
  · obtain ⟨q,h,_⟩ := Prefix.full e
    have z := return_trace_up f a g _ h
    rw [← Finset.sum_erase_add _ _ h.mem,account,← add_assoc,← add_assoc] at high ⊢
    exact (g _ h.last).2 h.last _ z high
  have d := Finset.not_nonempty_iff_eq_empty.mp e
  rw [d,Finset.sum_empty,add_zero] at high ⊢
  exact a.1 d high

theorem Frame.improved_up (f : Frame s t b.n b.hit)
    (high : 5 < Cuts.bill (heads s) (reflect (-1) (heads t)) (price true s t) (Sites.improved s t) k) :
    SlimEarned b (Cuts.bill (heads s) (reflect (-1) (heads t)) (price true s t) (Sites.improved s t) k) := by
  rw [billing] at high ⊢
  have r := f.routing (b := b)
  refine return_total_up f ?_ (fun _ i => r.after_up f i) high
  by_cases e : (transfers (heads s) (reflect (-1) (heads t)) k).Nonempty
  · obtain ⟨p,h⟩ := e
    obtain ⟨a,c,i,u⟩ := transferred h
    rw [single f.apart h,← u]
    exact r.opening_up f a c i
  rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty]
  exact no_first_up f

end SquareFold.Sites
