module

public import SquareFold.DualOrder
public import SquareFold.Neck

/-! Certificates for all completions of a partial balanced order. -/
@[expose] public section
namespace SquareFold.Circle
open Partial Projection
variable {n k r m : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool} {l : List ℕ}

theorem Incomplete.split (p : Incomplete c (k+1) (r+1) l) :
    Incomplete c k (r+1) l ∨ Incomplete c k r (k::l) := by
  obtain ⟨sz,rem,acc⟩ := p
  let a : Fin n := ⟨k,sz⟩
  have q : (remaining c (k+1)).card =
      (remaining c k).card + (if c a then 1 else 0) := rem_next c a
  by_cases h : c a = true
  · rw [ite_eq_left h] at q
    refine Or.inr ⟨by omega,by omega,?_⟩
    intro i
    rw [List.mem_cons,acc]
    by_cases e : i.val=k
    · have eq : i=a := Fin.ext e
      simp [eq,h,show a.val=k from rfl]
    exact ⟨fun t => ⟨by omega,(t.resolve_left e).2⟩,
      fun t => Or.inr ⟨by omega,t.2⟩⟩
  rw [ite_eq_right h] at q
  refine Or.inl ⟨by omega,by omega,?_⟩
  intro i
  rw [acc]
  exact and_congr_left fun ci => by
    have ne : i.val ≠ k := fun e => h ((congrArg c (show i=a from Fin.ext e)).symm.trans ci)
    omega

namespace Orbit

structure Ticket where
  size : ℕ
  tree : Tree size

def Ticket.test (m : ℕ) (q : Bits) (w : Ticket) : Bool :=
  decide (2 ≤ w.size ∧ w.size = q.length) &&
    w.tree.test (fun _ => rungTarget m) (fun i => q.getD i.val false) empty

theorem Ticket.proves {q : Bits} {w : Ticket} (h : w.test m q = true) : Proves m q := by
  obtain ⟨size,t⟩ := w
  simp only [Ticket.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,e⟩,ok⟩ := h
  subst size
  have eq : (fun i : Fin q.length => q.getD i.val false) = q.get := by
    funext i
    simp [List.getD]
  rw [eq] at ok
  exact ⟨a,t,ok⟩

inductive Forest (n : ℕ) where
  | basic (b : Neck n)
  | dual (a : Fin n)
  | single (b : Bool) (t : Ticket)
  | split (i j : ℕ) (x y : Ticket)
  | fork (zero one : Forest n)

namespace Forest
def test (m : ℕ) : ℕ → ℕ → List ℕ → Forest n → Bool
  | k,r,l,basic b => Neck.test m k r l b
  | _,_,l,dual a => opposite l a
  | k,r,l,single b t => t.test m (finish k r b ++ known n k l)
  | k,r,l,split i j x y =>
      decide (1 ≤ i ∧ i ≤ k-r ∧ 1 ≤ j ∧ j ≤ r) &&
      x.test m ((zeros i ++ ones j) ++ known n k l) &&
      y.test m ((ones (r-j+1) ++ zeros (k-r-i+1)) ++ known n k l)
  | k+1,r+1,l,fork z o => test m k (r+1) l z && test m k r (k::l) o
  | _,_,_,fork _ _ => false

theorem checked (v : valid m 0 c g) (big : 7 ≤ m) (canon : Least c)
    (p : Incomplete c k r l) {b : Forest n} (ok : test m k r l b = true) : Wins m g := by
  induction b generalizing k r l with
  | basic b =>
    rw [test] at ok
    exact Neck.checked v big canon.1 p.size p.rem p.acc ok
  | dual a =>
    rw [test] at ok
    exact False.elim (discard canon p ok)
  | single b t =>
    rw [test] at ok
    exact transfer_sublist v (p.single b) (Ticket.proves ok)
  | split i j x y =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lo,hi,lj,hj⟩,a⟩,b⟩ := ok
    rcases p.either lo hi lj hj with sub|sub
    · exact transfer_sublist v sub (Ticket.proves a)
    · exact transfer_sublist v sub (Ticket.proves b)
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

end Forest

def Checked (n m k r : ℕ) (l : List ℕ) :=
  ∃ b : Forest n, Forest.test m k r l b = true

theorem fork (z : Checked n m k (r+1) l) (o : Checked n m k r (k::l)) :
    Checked n m (k+1) (r+1) l := by
  obtain ⟨a,h⟩ := z
  obtain ⟨b,e⟩ := o
  exact ⟨.fork a b,by rw [Forest.test,Bool.and_eq_true]; exact ⟨h,e⟩⟩

theorem via_subwords (big : 7 ≤ m) (all : Checked (2*m) m (2*m) m []) : Search.Covered m := by
  intro j ok n c g v _
  have ej := ok.2.2.2 big
  subst j
  have eq : n = 2*m := v.1
  subst n
  rw [need,ite_eq_right (by omega)]
  apply least _ v
  intro c g valid' canonical
  obtain ⟨b,h⟩ := all
  apply Forest.checked valid' big canonical _ h
  refine ⟨le_rfl,?_,?_⟩
  · simpa only [remaining,Fin.isLt,true_and] using valid'.2.1
  · intro i
    simp [not_le_of_gt i.isLt]

end Orbit
end SquareFold.Circle
