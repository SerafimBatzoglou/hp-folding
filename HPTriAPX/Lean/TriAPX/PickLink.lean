module
public import TriAPX.ExtractRoof

/-! Lexicographic selection in the scan. The pool condition only
tests word indices of a contact against four stored endpoints. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {k s : ℕ} {f : Fold w}

def pickRank (S : Finset (Edge w)) (h : S.Nonempty) :=
  (S.image rankEdge).min' (h.image _)

theorem rank_unique (S : Finset (Edge w)) (h : S.Nonempty) :
    ∃! a, a ∈ S ∧ rankEdge a = pickRank S h := by
  obtain ⟨a,ha,e⟩ := mem_image.mp (min'_mem (S.image rankEdge) (h.image _))
  exact ⟨a,⟨ha,e⟩,fun _ k => rank_inj (k.2.trans e.symm)⟩

def pickEdge (S : Finset (Edge w)) (h : S.Nonempty) :=
  S.choose (fun a => rankEdge a = pickRank S h) (rank_unique S h)

theorem pickEdge_spec (S : Finset (Edge w)) (h : S.Nonempty) :
    pickEdge S h ∈ S ∧ ∀ a ∈ S, rankEdge (pickEdge S h) ≤ rankEdge a := by
  have t := choose_spec (fun a => rankEdge a = pickRank S h) S (rank_unique S h)
  refine ⟨t.1,fun a ha => ?_⟩
  rw [pickEdge,t.2]
  exact min'_le _ _ (mem_image_of_mem _ ha)

namespace GuardPair
variable (A : GuardPair w k)

def pool (f : Fold w) := f.scan.filter fun a =>
  A.front.lo ≤ a.1.val ∧ a.1.val ≤ A.front.hi ∧ A.rear.lo ≤ a.2.val ∧ a.2.val ≤ A.rear.hi

theorem mem_pool {a : Edge w} : a ∈ A.pool f ↔ A.Link f a := by
  rw [pool,mem_filter]
  exact ⟨fun ⟨u,x,y,z,t⟩ => ⟨u,⟨x,y⟩,z,t⟩,
    fun m => ⟨m.scan,m.first.1,m.first.2,m.second⟩⟩

theorem pool_bound (f : Fold w) : (A.pool f).card ≤ w.length^2 := by
  simpa only [Edge,Idx,Fintype.card_prod,Fintype.card_fin,pow_two] using card_le_univ (A.pool f)

variable (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k)
include cap odd tail small

theorem pool_ne : (A.pool f).Nonempty := by
  obtain ⟨a,m⟩ := A.force cap odd tail small
  exact ⟨a,A.mem_pool.mpr m⟩

def pick := pickEdge (A.pool f) (A.pool_ne cap odd tail small)

theorem picked : A.Link f (A.pick cap odd tail small) :=
  A.mem_pool.mp (pickEdge_spec _ (A.pool_ne cap odd tail small)).1

theorem least {a : Edge w} (m : A.Link f a) :
    rankEdge (A.pick cap odd tail small) ≤ rankEdge a :=
  (pickEdge_spec _ (A.pool_ne cap odd tail small)).2 _ (A.mem_pool.mpr m)

end GuardPair
end TriAPX
