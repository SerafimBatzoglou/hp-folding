module

public import SquareFold.Packed

/-! Absolute contact targets for a balanced subinterval of the input. The target may
be smaller than the auxiliary three-eighths bound used in the first certificates. -/
@[expose] public section
namespace SquareFold.Circle
open Partial Projection
variable {n k r m j W : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool}
  {f : Fin k → Fin n} {l : List ℕ}

namespace Orbit
def HitTarget (W : ℕ) (g : Fin n → ℕ) :=
  ∃ p : Plan n, p.accepts g = true ∧ W ≤ p.value g

def AtScore (m W : ℕ) : Prop :=
  ∀ {n : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}, valid m 0 c g → HitTarget W g

theorem undo_score {a : Fin n} (w : HitTarget W (g ∘ rot a)) : HitTarget W g := by
  obtain ⟨p,h,t⟩ := w
  obtain ⟨ck,sc⟩ := relabel_rot g a p
  exact ⟨_,ck.trans h,t.trans sc.ge⟩

theorem least_score (all : ∀ (c : Fin n → Bool) (g : Fin n → ℕ),
    valid m 0 c g → Least c → HitTarget W g)
    (v : valid m 0 c g) : HitTarget W g := by
  suffices ∀ t, ∀ (b : Fin n → Bool) (h : Fin n → ℕ), valid m 0 b h →
      key b = t → HitTarget W h from this _ c g v rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro b h good e
    by_cases a : Canonical b
    · by_cases second : ∀ i, key b ≤ key (flip b ∘ rot i)
      · exact all _ _ good ⟨a,second⟩
      push Not at second
      obtain ⟨i,lt⟩ := second
      exact undo_score (ih _ (lt.trans_eq e) _ _ (valid_rot (flip_valid good) i) rfl)
    unfold Canonical at a
    push Not at a
    obtain ⟨i,lt⟩ := a
    exact undo_score (ih _ (lt.trans_eq e) _ _ (valid_rot good i) rfl)

end Orbit

theorem score_fixed {s : Info k} {t : Tree k} (v : valid m j c g)
    (hf : StrictMono f) (size : 2 ≤ k) (fit : s.fits (merged g f))
    (h : t.test (fun _ => W) (c ∘ f) s = true) :
    Orbit.HitTarget W g := by
  obtain ⟨b,u,w,valid',change⟩ := merged_valid v hf size
  induction t generalizing s with
  | impossible =>
    rw [Tree.test,decide_eq_true_eq] at h
    exact False.elim (valid'.2.2.2.2.not_ge (h.2.trans (count fit h.1)))
  | leaf p =>
    simp only [Tree.test,Bool.and_eq_true,decide_eq_true_eq] at h
    have good : p.test s b = true := by
      rcases change with rfl|rfl
      · exact h.1.2
      rw [flip_test]; exact h.1.2
    obtain ⟨ok,le⟩ := Path.validated valid' fit good
    obtain ⟨ck,sc⟩ := lift_merged hf size g p.plan
    exact ⟨_,ck.trans ok,h.2.trans (le.trans sc.ge)⟩
  | branch i y z left right =>
    rw [Tree.test,Bool.and_eq_true] at h
    by_cases unit : merged g f i = 1
    · apply left _ h.1
      refine ⟨?_,fit.2⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|b
      · exact unit
      exact fit.1 _ b
    apply right _ h.2
    refine ⟨fit.1,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|b
    · exact unit
    exact fit.2 _ b

def ProvesAt (W : ℕ) (q : List Bool) :=
  2 ≤ q.length ∧ ∃ t : Tree q.length, t.test (fun _ => W) q.get empty = true

theorem transfer_at {q : List Bool} (v : valid m j c g)
    (sub : q.Sublist (List.ofFn c)) (p : ProvesAt W q) : Orbit.HitTarget W g := by
  obtain ⟨h,t,test⟩ := p
  obtain ⟨emb,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let f : Fin q.length → Fin n := fun i => (emb i).cast (List.length_ofFn (f := c))
  have eq : q.get = c ∘ f := by
    funext i
    rw [he,List.get_ofFn]
    rfl
  have mono : StrictMono f := fun _ _ lt => emb.strictMono lt
  rw [eq] at test
  exact score_fixed v mono h (by simp [Info.fits,empty]) test

namespace Orbit

def Ticket.atTest (W : ℕ) (q : Bits) (w : Ticket) : Bool :=
  decide (2 ≤ w.size ∧ w.size = q.length) &&
    w.tree.test (fun _ => W) (fun i => q.getD i.val false) empty

theorem Ticket.provesAt {q : Bits} {w : Ticket} (h : w.atTest W q = true) : ProvesAt W q := by
  obtain ⟨size,t⟩ := w
  simp only [Ticket.atTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,e⟩,ok⟩ := h
  subst size
  have eq : (fun i : Fin q.length => q.getD i.val false) = q.get := by
    funext i
    simp [List.getD]
  rw [eq] at ok
  exact ⟨a,t,ok⟩

inductive ShortForest (n : ℕ) where
  | dead
  | drop (a : Fin n)
  | dual (a : Fin n)
  | single (b : Bool) (t : Ticket)
  | split (i j : ℕ) (x y : Ticket)
  | fork (zero one : ShortForest n)

namespace ShortForest
def test (W : ℕ) : ℕ → ℕ → List ℕ → ShortForest n → Bool
  | k,r,_,dead => decide (k < r)
  | k,r,l,drop a => prunes k r l a
  | _,_,l,dual a => opposite l a
  | k,r,l,single b t => t.atTest W (finish k r b ++ known n k l)
  | k,r,l,split i j x y =>
      decide (1 ≤ i ∧ i ≤ k-r ∧ 1 ≤ j ∧ j ≤ r) &&
      x.atTest W ((zeros i ++ ones j) ++ known n k l) &&
      y.atTest W ((ones (r-j+1) ++ zeros (k-r-i+1)) ++ known n k l)
  | k+1,r+1,l,fork z o => test W k (r+1) l z && test W k r (k::l) o
  | _,_,_,fork _ _ => false

theorem checked (v : valid m 0 c g) (canon : Least c)
    (p : Incomplete c k r l) {b : ShortForest n} (ok : test W k r l b = true) : HitTarget W g := by
  induction b generalizing k r l with
  | dead =>
    rw [test,decide_eq_true_eq] at ok
    exact False.elim (ok.not_ge (p.rem ▸ rem_bound c k))
  | drop a =>
    rw [test] at ok
    exact False.elim (prune canon.1 p.rem p.acc ok)
  | dual a =>
    rw [test] at ok
    exact False.elim (discard canon p ok)
  | single b t =>
    rw [test] at ok
    exact transfer_at v (p.single b) (Ticket.provesAt ok)
  | split i j x y =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lo,hi,lj,hj⟩,a⟩,b⟩ := ok
    rcases p.either lo hi lj hj with sub|sub
    · exact transfer_at v sub (Ticket.provesAt a)
    · exact transfer_at v sub (Ticket.provesAt b)
  | fork z o left right =>
    cases k with
    | zero => cases r <;> simp [test] at ok
    | succ k =>
      cases r with
      | zero => simp [test] at ok
      | succ r =>
        rw [test,Bool.and_eq_true] at ok
        rcases p.split with s|s
        · exact left s ok.1
        exact right s ok.2

end ShortForest

def ShortRegion (W n m k r : ℕ) (l : List ℕ) : Prop :=
  ∀ (c : Fin n → Bool) (g : Fin n → ℕ), valid m 0 c g → Least c →
    Incomplete c k r l → HitTarget W g

namespace ShortRegion

theorem join (a : ShortRegion W n m k (r+1) l) (b : ShortRegion W n m k r (k::l)) :
    ShortRegion W n m (k+1) (r+1) l := by
  intro c g v canon p
  rcases p.split with z|o
  · exact a _ _ v canon z
  exact b _ _ v canon o

theorem regular (ok : ∃ b : ShortForest n, b.test W k r l = true) : ShortRegion W n m k r l := by
  intro c g v canon p
  obtain ⟨b,h⟩ := ok
  exact ShortForest.checked v canon p h

theorem sufficient (all : ShortRegion W (2*m) m (2*m) m []) : AtScore m W := by
  intro n c g v
  have eq : n = 2*m := v.1
  subst n
  apply least_score _ v
  intro c g valid' canonical
  apply all c g valid' canonical
  refine ⟨le_rfl,?_,?_⟩
  · simpa only [remaining,Fin.isLt,true_and] using valid'.2.1
  · intro i
    simp [not_le_of_gt i.isLt]

end ShortRegion
end Orbit
end SquareFold.Circle
