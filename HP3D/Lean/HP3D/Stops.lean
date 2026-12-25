module

public import HP3D.RayCount

/-! A charge may name any one flag along its interval. The flag fixes
both endpoints, so one named flag cannot be used by different charges. -/
@[expose] public section
namespace HP3D.Upper.Lines

open Finset Function
variable {α β : Type} [DecidableEq α] (L : Lines α) {x y z : α} {i j : ℕ}

theorem rewind (h : L.move^[j] x ∈ L.reach (i+j)) : x ∈ L.reach i := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [← add_assoc,iterate_succ_apply'] at h
    obtain ⟨⟨u,p,e⟩,_⟩ := L.mem_reach.mp h
    apply ih
    exact L.inj e ▸ p

theorem source (h : y ∈ L.reach i) : ∃ x ∈ L.start, L.move^[i] x = y := by
  induction i generalizing y with
  | zero => exact ⟨y,h,rfl⟩
  | succ i ih =>
    obtain ⟨⟨u,p,rfl⟩,_⟩ := L.mem_reach.mp h
    obtain ⟨v,t,rfl⟩ := ih p
    exact ⟨v,t,iterate_succ_apply' ..⟩

theorem no_later (g : y ∈ L.good i) {k : ℕ}
    (q : L.move^[k] y ∈ L.reach (i+k)) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [iterate_succ_apply,show i+(k+1) = i+1+k by omega] at q
    exact (L.no_out y (mem_inter.mp g).2 (L.reach_sub _ (L.rewind q))).elim

def visits (x : α) (i : ℕ) (y : α) := ∃ k ≤ i, L.move^[k] x = y

theorem shared (g : y ∈ L.good i) (h : z ∈ L.good j) (a : L.visits x i y)
    (b : L.visits x j z) : i = j ∧ y = z := by
  obtain ⟨k,u,rfl⟩ := a
  obtain ⟨l,v,rfl⟩ := b
  have p := (mem_inter.mp g).1
  have q := (mem_inter.mp h).1
  have e : i-k = j-l := L.disjoint
    (L.rewind (by rwa [Nat.sub_add_cancel u]))
    (L.rewind (by rwa [Nat.sub_add_cancel v]))
  have eq : k = l := by
    rcases le_total k l with le|le
    · have t := L.no_later (k := l-k) g (by
        rw [← iterate_add_apply,show l-k+k = l by omega,show i+(l-k) = j by omega]
        exact q)
      omega
    have t := L.no_later (k := k-l) h (by
      rw [← iterate_add_apply,show k-l+l = k by omega,show j+(k-l) = i by omega]
      exact p)
    omega
  exact ⟨by omega,by rw [eq]⟩

def Pays (slots : Finset β) (ref : ℕ → β → α) :=
  ∀ i y, y ∈ L.good i → ∃ t < i, ∃ z ∈ slots, L.visits (ref t z) i y

theorem cost (slots : Finset β) (ref : ℕ → β → α) (p : L.Pays slots ref) :
    ∑ i ∈ range 11, (10-i)*(L.good i).card ≤ 45*slots.card := by
  classical
  let src : Finset ((_:ℕ) × α) := (range 11).sigma (fun i => L.good i)
  let dst := (range 10) ×ˢ slots
  have choose (a : (_:ℕ) × α) (ha : a ∈ src) :
      ∃ b ∈ dst, b.1 < a.1 ∧ L.visits (ref b.1 b.2) a.1 a.2 := by
    obtain ⟨l,g⟩ := mem_sigma.mp ha
    obtain ⟨t,lt,z,c,w⟩ := p _ _ g
    have := mem_range.mp l
    exact ⟨(t,z),mem_product.mpr ⟨mem_range.mpr (by omega),c⟩,lt,w⟩
  choose f ok lt vis using choose
  let name := fun a : src => f a.val a.property
  have inj : Injective name := by
    rintro ⟨⟨i,y⟩,hy⟩ ⟨⟨j,z⟩,hz⟩ e
    have a := vis _ hy
    have b := vis _ hz
    unfold name at e
    rw [e] at a
    obtain ⟨r,s⟩ := L.shared (mem_sigma.mp hy).2 (mem_sigma.mp hz).2 a b
    simp only at r s
    subst j z
    rfl
  let weight : ℕ × β → ℕ := fun b => 9-b.1
  calc
    _ = ∑ a ∈ src, (10-a.1) := by
      simp [src,Finset.sum_sigma,Nat.mul_comm]
    _ = ∑ a : src, (10-a.val.1) := (Finset.sum_attach ..).symm
    _ ≤ ∑ a : src, weight (name a) := by
      apply sum_le_sum
      intro a _
      have e := lt a.val a.property
      unfold name weight
      omega
    _ = ∑ b ∈ Finset.univ.image name, weight b := (sum_image inj.injOn).symm
    _ ≤ ∑ b ∈ dst, weight b := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro b hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
      exact ok _ _
    _ = 45*slots.card := by
      rw [show dst = range 10 ×ˢ slots from rfl,Finset.sum_product]
      simp only [weight,sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum]
      rw [show (∑ i ∈ range 10, (9-i)) = 45 by decide,mul_comm]

theorem eleven (slots : Finset β) (ref : ℕ → β → α) (p : L.Pays slots ref) :
    11*L.start.card ≤ L.all.card + 9*L.last.card + 45*slots.card :=
  L.count.trans (Nat.add_le_add_left (L.cost slots ref p) _)

end HP3D.Upper.Lines
