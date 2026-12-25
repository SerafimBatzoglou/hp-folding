module

public import CubicHP.Unroll

/-! Three contacts across the two arms at each interior front rank.
Exclude the first rank of each track and the possible final dummy. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm Circle
noncomputable section

abbrev Edge := ℕ × ℕ

def rows (n : ℕ) : Finset ℕ := Finset.range (n-1) \ {0,n/2}
def near (n i : ℕ) : Finset ℕ := {i,i-1,n-1-i}

variable {n i j k a : ℕ} {w : Word} {xs ys : Tags}

theorem in_rows (h : i ∈ rows n) : 0 < i ∧ i+1 < n ∧ i ≠ n/2 := by
  simp [rows] at h
  omega

theorem near_bound (h : i ∈ rows n) (v : j ∈ near n i) : j+1 < n := by
  have := in_rows h
  simp [near] at v
  omega

theorem rows_count (h : 4 ≤ n) : (rows n).card = n-3 := by
  have q : ({0,n/2} : Finset ℕ) ⊆ Finset.range (n-1) := by
    intro i hi
    simp at hi ⊢
    omega
  have e := Finset.card_sdiff_add_card_eq_card q
  simp [show 0 ≠ n/2 by omega] at e
  unfold rows
  omega

theorem near_count (h : i ∈ rows n) (e : n%2 = 0) : (near n i).card = 3 := by
  have := in_rows h
  simp [near,show i ≠ i-1 by omega,show i ≠ n-1-i by omega,show i-1 ≠ n-1-i by omega]

theorem near_touch (h : i ∈ rows n) (v : j ∈ near n i) (e : n%2 = 0) :
    Adj (center n false i) (center n true j) := by
  have := in_rows h
  simp [near] at v
  unfold center flip row
  split_ifs <;> simp [exchange,X,Y,Z,Adj,dirs,Prod.mk_sub_mk]
  all_goals unfold top at *
  all_goals omega

namespace Rail.OK

theorem inject {r : Rail} {b : Bool} (h : r.OK n b xs ys) (u : i < n) (v : j < n)
    (e : r.mark i = r.mark j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((h.lt l v).ne e)
  · exact l
  exact False.elim ((h.lt l u).ne e.symm)

end Rail.OK

namespace Belt

structure Marked (c : Belt) (w : Word) (a : ℕ) (xs ys : Tags) : Prop extends OK c xs ys where
  start : a ≤ 2*period w
  exact_length : c.length = period w
  left : ∀ i, i+1 < c.n → letter w a (c.front.mark i)
  right : ∀ j, j+1 < c.n → letter w a (c.e-c.back.mark j)

def pair (c : Belt) (i j : ℕ) : Edge := (c.front.mark i,c.e-c.back.mark j)

def bridges (c : Belt) :=
  (rows c.n).biUnion fun i => (near c.n i).image (c.pair i)

variable {c : Belt}

theorem OK.bridge_count (h : c.OK xs ys) : c.bridges.card = 3*(c.n-3) := by
  have p := h.front.safe.period
  have := h.front.size
  have eq (i : ℕ) (u : i ∈ rows c.n) : ((near c.n i).image (c.pair i)).card = 3 := by
    rw [← near_count u h.front.even]
    apply Finset.card_image_iff.mpr
    intro j v k z e
    have m := near_bound u v
    have r := near_bound u z
    have q := h.back.bound (show j < c.n by omega)
    have t := h.back.bound (show k < c.n by omega)
    have d := congrArg Prod.snd e
    change c.e-c.back.mark j = c.e-c.back.mark k at d
    apply h.back.inject (by omega) (by omega)
    unfold Belt.e at d
    omega
  unfold bridges
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl eq,Finset.sum_const,rows_count (by omega),smul_eq_mul,Nat.mul_comm]
  intro i u j v ne
  apply Finset.disjoint_left.mpr
  intro x m r
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨q,_,d⟩ := Finset.mem_image.mp r
  have := in_rows u
  have := in_rows v
  exact ne (h.front.inject (by omega) (by omega) (congrArg Prod.fst d.symm))

theorem OK.bridge_span (h : c.OK xs ys) {x : Edge} (u : x ∈ c.bridges) :
    x.1 ≤ c.a ∧ c.d ≤ x.2 := by
  obtain ⟨i,m,r⟩ := Finset.mem_biUnion.mp u
  obtain ⟨j,s,rfl⟩ := Finset.mem_image.mp r
  have := in_rows m
  have := near_bound m s
  have := h.back.bound (show j < c.n by omega)
  exact ⟨h.front.bound (show i < c.n by omega),show c.d ≤ c.e-c.back.mark j by unfold e; omega⟩

theorem Marked.bridge (h : c.Marked w a xs ys) {x : Edge} (u : x ∈ c.bridges) :
    Contact w a c.path x.1 x.2 := by
  obtain ⟨i,m,r⟩ := Finset.mem_biUnion.mp u
  obtain ⟨j,s,rfl⟩ := Finset.mem_image.mp r
  obtain ⟨z,l,_⟩ := in_rows m
  have q := near_bound m s
  have f : c.front.mark i < c.a := h.front.lt (by omega) (by omega)
  have b := h.back.bound (show j < c.n by omega)
  have p := h.front.lt z (by omega)
  have t := h.sizes
  have k := h.exact_length
  have g : c.d ≤ c.e-c.back.mark j := by unfold e; omega
  change Contact w a c.path (c.front.mark i) (c.e-c.back.mark j)
  refine ⟨by omega,by omega,by omega,h.left i l,h.right j q,?_⟩
  rw [Belt.first f.le,h.reverse b,h.front.at_mark (by omega),h.back.at_mark (by omega)]
  exact near_touch m s h.front.even

theorem Marked.cycle (h : c.Marked w a xs ys) : Circuit c.path (period w) :=
  h.exact_length ▸ h.circuit

def Marked.fold (h : c.Marked w a xs ys) : Fold w := unroll h.cycle h.start

theorem Marked.base (h : c.Marked w a xs ys) : 3*(c.n-3) ≤ h.fold.score := by
  rw [← h.bridge_count]
  exact unroll_score h.cycle h.start c.bridges (fun _ => h.bridge)

end Belt
end
end CubicHP.Ratio.Weave
