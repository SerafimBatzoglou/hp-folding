module

public import FccHP.StripeMarks

/-! Direct interior estimate for FINITE. It suffices to exhibit
the listed black segments and the HP pairs of each retained visit. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {l a r y z x : ℤ}

structure Visit where
  l : ℤ
  a : ℤ
  r : ℤ
  y : ℤ
  z : ℤ

def Visit.black (v : Visit) := stripe v.l v.r v.y v.z
def Visit.marked (v : Visit) := pairs v.l v.a v.r v.y v.z
def Visit.sites (v : Visit) := v.black ∪ v.marked

theorem stripe_loss {α : Type} (I : Finset α) (v : α → Visit)
    (full : ∀ i ∈ I, Full f (v i).l (v i).a (v i).r (v i).y (v i).z)
    (paired : ∀ i ∈ I, Paired f (v i).l (v i).a (v i).r (v i).y (v i).z)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (v i).sites (v j).sites) :
    f.deficit + 24*(∑ i ∈ I, (v i).black.card) ≤ 24*(hs w).card := by
  refine f.interior_loss I (fun i => (v i).black) (fun i => (v i).marked)
    (fun i m => (full i m).sub) ?_ (fun i m => (paired i m).sub) ?_
    (fun i m => (full i m).cover)
  · intro i m j n ne
    exact (dis i m j n ne).mono Finset.subset_union_left Finset.subset_union_left
  · intro i m j n ne
    exact (dis i m j n ne).mono Finset.subset_union_right Finset.subset_union_right

end FccHP.Stack
