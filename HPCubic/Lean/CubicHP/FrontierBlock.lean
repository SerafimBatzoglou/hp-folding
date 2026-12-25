module

public import CubicHP.FrontierGrant

/-! A block is split as u ++ v, with u empty or one letter.
The first mask checks matches crossing the entire block as well
as the best completion on u. The second handles a fresh start on v. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

def ready (p : Bag) := proper p && p.all fun e => 0 < e.1

structure Plan where
  table : ℕ
  initial : ℕ
  final : ℕ

structure Prepared (d : Key) (g : Bag) (u v : Stream) (a : Plan) : Prop where
  rules : proper g
  transitions : good d u v a.table
  first : a.initial = 1 ||| supply a.table g
  last : ∃ t, good d [] v t ∧ a.final = ask 1 0 ||| supply t g

def raw (a : Plan) (p : Bag) := a.initial ||| supply a.table p

def result (a : Plan) (p : Bag) (m : ℕ) := raw a p ||| (a.final <<< m)

def test (a : Plan) (p : Bag) (want mid gain loss : ℕ) : Bool :=
  mid < 128 && gain < 128 && hit (raw a p) 0 mid &&
  hit (result a p mid) 1 gain && pass want (result a p mid) gain loss

variable {d : Key} {p q g : Bag} {u v : Stream} {a : Plan} {i b m h l : ℕ}

theorem ready_prop (w : ready p) : proper p := (Bool.and_eq_true_iff.mp w).1

theorem ready_mem (w : ready p) (e : (i,h) ∈ p) : 0 < i ∧ h < 128 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp w).2 _ e),
    (proper_entry (ready_prop w) e).2⟩

namespace Prepared
variable (c : Prepared d g u v a)
include c

theorem first_bit (w : ready p) (y : b < 256) (z : hit (raw a p) i b) :
    Grant (unpack d g) (unpack d p) (stage u v i) (tail d i) b := by
  rw [raw,c.first,hit_or,hit_or] at z
  rcases z with (z|z)|z
  · have f : b = 0 := by
      by_contra! t
      have k : hit (fill 0 0) i b := by simpa [fill,low] using z
      have := hit_fill y (by decide : 0 < 256) k
      omega
    rw [f]; exact zero _ _ _ _
  · exact (grant_supply c.transitions c.rules (List.subset_append_right ..) y z).2
  exact (grant_supply c.transitions (ready_prop w) (List.subset_append_left ..) y z).2

theorem final_bit (y : b < 256) (z : hit a.final i b) :
    b < 128 ∧ Grant (unpack d g) [] v (tail d i) b := by
  obtain ⟨t,ok,f⟩ := c.last
  rw [f,hit_or] at z
  rcases z with z|z
  · have k : hit (fill 1 0) i b := by simpa [fill,low,ask] using z
    have := hit_fill y (by decide : 0 < 256) k
    have e : b = 0 := by omega
    rw [e]; exact ⟨by decide,zero _ _ _ _⟩
  obtain ⟨r,s⟩ := grant_supply ok c.rules (b := []) (g := unpack d g)
    (List.subset_append_right ..) y z
  refine ⟨r,?_⟩
  by_cases e : i = 0
  · -- Only an empty rule can occupy this slot. Its block is empty,
    -- so discard v as ordinary before using the completion.
    subst i
    intro w r n o g₁
    obtain ⟨k,u,w⟩ := s _ _ _ o g₁
    exact ⟨_,.fresh (skip v u.start),w⟩
  rw [show v = stage [] v i by simp [stage,e]]
  exact s

theorem paid (w : ready p) (y : b < 256) (z : hit (result a p m) i b)
    (pos : 0 < i) (s : m < 128) (t : hit (raw a p) 0 m) :
    Grant (unpack d g) (unpack d p) (u++v) (tail d i) b := by
  rcases hit_or.mp z with j|j
  · have r := c.first_bit w y j
    rw [stage,ite_eq_right pos.ne'] at r
    exact r
  obtain ⟨k,r⟩ := raised (fun _ _ h f => (c.final_bit h f).1) y s j
  have f : Grant (unpack d g) (unpack d p) u [] m := c.first_bit w (by omega) t
  have q := f.join (c.final_bit (b := b-m) (by omega) r).2
  rwa [Nat.add_sub_of_le k] at q

theorem move (wp : ready p) (wq : ready q) (ok : test a p (wants q) m h l) :
    Move (unpack d g) (unpack d p) (u++v) (unpack d q) ((h:ℤ)-l) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨s,k⟩,t⟩,b⟩,y⟩ := ok
  have base : Grant (unpack d g) (unpack d p) (u++v) [] h :=
    c.paid wp (by omega) b (by decide) s t
  intro z n f
  cases f with
  | fresh f =>
    obtain ⟨j,r,q⟩ := base _ _ _ (show Reads [] z z from rfl) f
    exact ⟨j,r,by omega⟩
  | @carry v n r e matchR f =>
    obtain ⟨⟨i,x⟩,a,rfl⟩ := List.mem_map.mp e
    obtain ⟨pos,u⟩ := ready_mem wq a
    simp only at matchR ⊢
    by_cases d : x ≤ l
    · obtain ⟨j,r,q⟩ := base _ _ _ (show Reads [] z z from rfl) (f.ignore matchR)
      exact ⟨j,r,by omega⟩
    have z := passed y u k (wanted a) (by omega)
    obtain ⟨j,r,q⟩ := c.paid wp (by omega) z pos s t _ _ _ matchR f
    exact ⟨j,r,by omega⟩

end Prepared
end CubicHP.Ratio.Frontier.Packed
