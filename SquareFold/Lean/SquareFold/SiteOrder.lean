module

public import SquareFold.SiteDistance

/-! Compare the order from the combinatorial cuts and the two
orders obtained by lifting actual sites. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

structure Order (s : Finset ℤ) (n : ℤ) (F r : ℤ → ℤ) : Prop where
  inj : ∀ a ∈ heads s, ∀ c ∈ heads s, r a = r c → a=c
  go : ∀ a ∈ heads s, ∀ c ∈ heads s, r a < r c → Forward n a c (F c-F a)

def asc (s t : Finset ℤ) (k : ℤ) := Cuts.pos (heads s) (reflect (-1) (heads t)) k
def desc (s t : Finset ℤ) (k c : ℤ) := -asc s t k (-1-c)

variable {s t : Finset ℤ} {n a c : ℤ} {P : ℤ → Prop} {F r : ℤ → ℤ}

theorem Frame.left_order (h : Frame s t n P) (k : ℤ) :
    Order s n (left s t n k) (asc s t k) where
  inj _ ha _ hc eq := Cuts.pos_inj (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hc) eq
  go a ha c hc lt := by
    have := h.width (head_mem ha) (head_mem hc)
    have := h.width (head_mem hc) (head_mem ha)
    obtain ⟨l,v,u⟩ := axis_less (n := n) (Finset.mem_union_left _ ha)
      (Finset.mem_union_left _ hc) (by omega) lt
    exact ⟨sub_pos.mpr l,u,v⟩

theorem Frame.right_order (h : Frame s t n P) (k : ℤ) :
    Order t n (right s t n k) (desc s t k) where
  inj a ha c hc eq := by
    have v := Cuts.pos_inj (Finset.mem_union_right (heads s) (Frame.mem_right ha))
      (Finset.mem_union_right _ (Frame.mem_right hc)) (c := k) (neg_inj.mp eq)
    omega
  go a ha c hc lt := by
    have := h.swap.width (head_mem ha) (head_mem hc)
    have := h.swap.width (head_mem hc) (head_mem ha)
    obtain ⟨l,v,u⟩ := axis_less (n := n) (k := k)
      (Finset.mem_union_right (heads s) (Frame.mem_right hc))
      (Finset.mem_union_right _ (Frame.mem_right ha)) (by omega) (neg_lt_neg_iff.mp lt)
    unfold right
    constructor <;> omega

theorem Order.consecutive (q : Order s n F r) (i : a ∈ heads s) (j : c ∈ heads s)
    (l : r a < r c) (clear : ∀ z ∈ heads s, r a < r z → r z < r c → False) :
    Consecutive s c (F c-F a) := by
  intro z hz low short
  have := (q.go a i c j l).bound
  rcases lt_trichotomy (r z) (r c) with u|u|u
  · rcases lt_trichotomy (r a) (r z) with v|v|v
    · exact clear z hz v u
    · have e := q.inj _ i _ hz v
      subst z
      have := q.go a i c j l
      have := this.jump
      omega
    have := (q.go _ hz _ i v).pos
    obtain ⟨_,_,_⟩ := q.go _ hz _ j u
    omega
  · exact low.ne (q.inj _ hz _ j u)
  have := (q.go _ i _ hz (l.trans u)).bound
  obtain ⟨_,_,_⟩ := q.go _ j _ hz u
  omega

end SquareFold.Sites
