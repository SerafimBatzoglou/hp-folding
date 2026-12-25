module
public import TriAPX.Optimum

/-! Retained components. A component must attain the port budget
and cannot share a port with another component. -/
@[expose] public section
namespace TriAPX
open Finset

def loss (P : Ports) (X : Finset Site) : ℕ :=
  5 * X.card - ((inside X).card + (X.biUnion P).card)

structure Clean (P : Ports) (X C : Finset Site) : Prop where
  sub : C ⊆ X
  joined : Joined C
  closed : ClosedIn C X
  tight : loss P C = 0
  privatePorts : ∀ x ∈ X, ∀ y ∈ P x, y ∈ C.biUnion P → x ∈ C

variable {P : Ports} {X Y Z C D : Finset Site}

theorem External.loss_eq (p : External P X) :
    loss P X + (inside X).card + (X.biUnion P).card = 5 * X.card := by
  have := p.budget
  unfold loss
  omega

theorem Clean.counts (h : Clean P X C) (p : External P X) :
    (inside C).card + 6 = 4 * C.card ∧ (C.biUnion P).card = C.card + 6 ∧
      (halo C).card = C.card + (C.biUnion P).card := by
  have u := p.subset h.sub
  have a := u.loss_eq
  rw [h.tight,Nat.zero_add] at a
  exact h.joined.rigid_counts u a

theorem Joined.contained (c : Joined C) (sub : C ⊆ X) (hd : ClosedIn D X)
    (meet : (C ∩ D).Nonempty) : C ⊆ D := by
  by_cases eq : C ∩ D = C
  · exact fun _ hx => (mem_inter.mp (show _ ∈ C ∩ D from eq.symm ▸ hx)).2
  obtain ⟨x,hx,nx,y,hy,a⟩ := c.cross _ inter_subset_left meet eq
  exact (nx (mem_inter.mpr ⟨hx,hd _ (sub hx) _ (mem_inter.mp hy).2 a⟩)).elim

theorem Clean.unique (a : Clean P X C) (b : Clean P X D)
    {x : Site} (hx : x ∈ C) (hy : x ∈ D) : C = D :=
  Subset.antisymm (a.joined.contained a.sub b.closed ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
    (b.joined.contained b.sub a.closed ⟨x,mem_inter.mpr ⟨hy,hx⟩⟩)

theorem Clean.lift (a : Clean P Y C) (s : Y ⊆ X) (b : ClosedIn Y X)
    (cover : X ⊆ Y ∪ Z) {Q : Finset Site} (reserve : Disjoint (C.biUnion P) (Q ∪ Z.biUnion P)) :
    Clean P X C ∧ Disjoint (C.biUnion P) Q := by
  refine ⟨⟨a.sub.trans s, a.joined, ?_, a.tight, ?_⟩, ?_⟩
  · intro x hx y hy e
    exact a.closed x (b x hx y (a.sub hy) e) y hy e
  · intro x hx y hxy hy
    rcases mem_union.mp (cover hx) with h|h
    · exact a.privatePorts x h y hxy hy
    exact (disjoint_left.mp reserve hy (mem_union_right _ (mem_biUnion.mpr ⟨x,h,hxy⟩))).elim
  · exact disjoint_left.mpr fun _ hy h => disjoint_left.mp reserve hy (mem_union_left _ h)

theorem ClosedIn.diff (c : ClosedIn Y X) : ClosedIn (X \ Y) X := by
  intro x hx y hy a
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨hx,fun h => hn (c y hm x h a.symm)⟩

theorem loss_split (p : External P X) (s : Y ⊆ X) (c : ClosedIn Y X) :
    loss P X = loss P Y + loss P (X \ Y) +
      (Y.biUnion P ∩ (X \ Y).biUnion P).card := by
  have h := p.loss_eq
  rw [inside_card_split s c] at h
  have cy := (p.subset s).loss_eq
  have cz := (p.subset (show X \ Y ⊆ X from sdiff_subset)).loss_eq
  have t := card_union_add_card_inter (Y.biUnion P) ((X \ Y).biUnion P)
  rw [← union_biUnion, union_sdiff_of_subset s] at t
  have := card_sdiff_add_card_eq_card s
  omega

theorem Joined.port_cost (c : Joined X) (p : External P X) :
    (X.biUnion P).card ≤ X.card + 6 + loss P X := by
  have := c.halo_bound p.sparse
  have := p.halo
  have := p.loss_eq
  omega

end TriAPX
