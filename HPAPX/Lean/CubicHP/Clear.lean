module

public import CubicHP.Coverage

/-! The second exceptional neighborhood. It covers both original seeds
    and leaves with competing owners, each charged by its middle site. -/
@[expose] public section
namespace CubicHP
namespace Spell
variable {g m a b r : ℕ} {ss : List Strand} {f : Fold (word g m ss)} {x y t : Site}

structure Clear (f : Fold (word g m ss)) (a : ℕ) (x : Site) : Prop where
  ready : f.Ready a x
  single : ∀ i ∈ overlap f, f.pos i ∉ box a x

theorem Clear.near (c : Clear f a x) (u : y ∈ box r x) (le : r+b ≤ a := by omega) :
    Clear f b y :=
  ⟨c.ready.near u le,fun i hi e => c.single i hi (box_mono (box_add u e) le)⟩

theorem Clear.weaken (c : Clear f a x) (le : b ≤ a := by omega) : Clear f b x :=
  c.near (box_refl 0 x) (by omega)

theorem Clear.move (c : Clear f a x) (u : t ∈ dirs) (le : b+1 ≤ a := by omega) :
    Clear f b (x+t) := c.near (adj_box (adj_add u _)) (by omega)

noncomputable def marked (f : Fold (word g m ss)) (a : ℕ) :=
  f.seedZone a ∪ ((overlap f).image f.pos).biUnion (box a)

theorem clear_away (h : x ∉ marked f a) : Clear f a x := by
  rw [marked,Finset.mem_union] at h
  refine ⟨Fold.ready_away (syntax_word ..).capped (fun t => h (.inl t)),?_⟩
  exact fun i hi u => h (.inr (Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_image_of_mem _ hi,box_symm u⟩))

end Spell
namespace Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

theorem marked_bound (pos : 0 < w) (f : Fold (G.word name)) (a : ℕ) :
    (marked f a).card ≤
      (f.deficit+12*g) * (1+(2*coverRadius w+1)^3) * (2*a+1)^3 := by
  have first := G.zone name f a
  have second := (thick_bound a ((overlap f).image f.pos)).trans
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans (G.multiple_bound name pos f)))
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add first second).trans ?_)
  rw [Nat.mul_add _ 1, Nat.mul_one,← Nat.add_mul]

/-- The numerical margin of Section 7, with room for the first and last
    two packets per supply strand. Packet reference injectivity is separate. -/
theorem two_box_cost (pos : 0 < w) (f : Fold (G.word name)) :
    (marked f (100000*K w)).card + 4*g ≤ 10^37 * (K w)^6 * (f.deficit+g) := by
  have k : 1 ≤ K w := by unfold K; omega
  have d : f.deficit+12*g ≤ 12*(f.deficit+g) := by omega
  have p := Nat.pow_le_pow_left (show 2*coverRadius w+1 ≤ 600*K w by unfold coverRadius; omega) 3
  have q := Nat.pow_le_pow_left (show 2*(100000*K w)+1 ≤ 300000*K w by omega) 3
  have u : 1 ≤ (K w)^3 := Nat.one_le_pow 3 _ k
  have v : 1 ≤ (K w)^6 := Nat.one_le_pow 6 _ k
  rw [Nat.mul_pow] at p q
  have a : 1+(2*coverRadius w+1)^3 ≤ (1+600^3)*(K w)^3 := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add u p
  have bound := (G.marked_bound name pos f (100000*K w)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul d a) q)
  have eq : 12*(f.deficit+g) * ((1+600^3)*(K w)^3) * (300000^3*(K w)^3) =
      (12*(1+600^3)*300000^3) * ((K w)^6 * (f.deficit+g)) := by
    rw [show (K w)^6 = (K w)^3*(K w)^3 from Nat.pow_add _ 3 3]
    ac_rfl
  rw [eq] at bound
  have low : g ≤ (K w)^6*(f.deficit+g) :=
    (show g ≤ f.deficit+g by omega).trans (Nat.le_mul_of_pos_left _ v)
  rw [Nat.mul_assoc (10^37)]
  omega

end Graph
end CubicHP
