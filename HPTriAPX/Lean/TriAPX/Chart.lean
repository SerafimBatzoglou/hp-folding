module
public import TriAPX.Width

/-! Put two rows horizontally with normalized lower-left corner. The
charts preserve adjacency in both directions on the entire lattice. -/
@[expose] public section
namespace TriAPX
open Finset

structure Chart where
  map : Site ≃ Site
  adj : ∀ x y, Adj (map x) (map y) ↔ Adj x y

namespace Chart

def standard : Chart where
  map := Equiv.refl _
  adj _ _ := Iff.rfl

def exchange : Chart where
  map := Equiv.prodComm ℤ ℤ
  adj x y := by
    change Adj (x.2,x.1) (y.2,y.1) ↔ Adj x y
    simp only [Adj,dirs,Prod.mk_sub_mk,mem_insert,mem_singleton,Prod.ext_iff,
      Prod.fst_sub,Prod.snd_sub]
    omega

def skew : Chart where
  map := {
    toFun := fun z => (z.1,z.1-z.2)
    invFun := fun z => (z.1,z.1-z.2)
    left_inv := by intro z; exact Prod.ext rfl (by dsimp; omega)
    right_inv := by intro z; exact Prod.ext rfl (by dsimp; omega) }
  adj x y := by
    change Adj (x.1,x.1-x.2) (y.1,y.1-y.2) ↔ Adj x y
    simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
    omega

def shift (e : Chart) (t : Site) : Chart where
  map := (Equiv.addRight t).trans e.map
  adj x y := by
    change Adj (e.map (x+t)) (e.map (y+t)) ↔ Adj x y
    rw [e.adj,Adj,Adj,add_sub_add_right_eq_sub]

end Chart

def axialBox (a b c d l h : ℤ) (z : Site) : Prop :=
  (a ≤ z.1 ∧ z.1 ≤ b) ∧ (c ≤ z.2 ∧ z.2 ≤ d) ∧ (l ≤ z.1-z.2 ∧ z.1-z.2 ≤ h)

variable {X : Finset Site}

theorem Sharp.orient (s : Sharp X) (di : Diamond X) (big : 6 < X.card) :
    ∃ (e : Chart) (a b c d l h : ℤ), c ≤ d ∧ d ≤ c+1 ∧
       ∀ z, e.map z ∈ X ↔ axialBox a b c d l h z := by
  obtain ⟨a,b,c,d,l,h,r⟩ := bounds_exist s.joined.ne
  have box : ∀ z, z ∈ X ↔ axialBox a b c d l h z :=
    fun _ => ⟨r.member, fun g => r.fill s di g.1 g.2.1 g.2.2⟩
  obtain ⟨w,hw⟩ := s.joined.ne
  have g := r.member hw
  rcases r.width s di big with narrow|narrow|narrow
  · refine ⟨Chart.exchange,c,d,a,b,-h,-l,by omega,narrow,?_⟩
    intro z
    change (z.2,z.1) ∈ X ↔ _
    rw [box]
    simp only [axialBox]
    omega
  · exact ⟨Chart.standard,a,b,c,d,l,h,by omega,narrow,box⟩
  refine ⟨Chart.skew,a,b,l,h,c,d,by omega,narrow,?_⟩
  intro z
  change (z.1,z.1-z.2) ∈ X ↔ _
  rw [box]
  simp only [axialBox]
  omega

def rowSites (p l r : ℤ) (z : Site) : Prop :=
  (z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 < p) ∨ (z.2 = 1 ∧ l ≤ z.1 ∧ z.1 < r)

def smallBox : Finset Site := {(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)}

theorem not_small (big : 6 < X.card) (e : Chart)
    (bound : ∀ z, e.map z ∈ X → 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) : False := by
  have a : X.card ≤ smallBox.card := by
    refine card_le_card_of_injOn e.map.symm ?_ e.map.symm.injective.injOn
    intro z hz
    obtain ⟨a,rfl⟩ := e.map.surjective z
    have := bound a hz
    change e.map.symm (e.map a) ∈ smallBox
    rw [Equiv.symm_apply_apply]
    simp only [smallBox,mem_insert,mem_singleton,Prod.ext_iff]
    omega
  have b : smallBox.card = 6 := by decide +kernel
  omega

structure Rows (X : Finset Site) (e : Chart) (p l r : ℤ) : Prop where
  left : 0 ≤ l ∧ l ≤ 1
  right : p ≤ r ∧ r ≤ p+1
  size : 4 ≤ r
  mem : ∀ z, e.map z ∈ X ↔ rowSites p l r z

theorem Sharp.rows (s : Sharp X) (di : Diamond X) (big : 6 < X.card) :
    ∃ (e : Chart) (p l r : ℤ), Rows X e p l r := by
  obtain ⟨e,a,b,c,d,l,h,le,small,mem⟩ := s.orient di big
  let t := max a (l+c)
  let v := e.shift (t,c)
  have tr (z : Site) : v.map z ∈ X ↔ axialBox a b c d l h (z.1+t,z.2+c) :=
    mem _
  have full : d = c+1 := by
    by_contra bad
    have eq : ∀ y, v.map y ∈ X → y.2 = 0 := by
      intro y hy
      have := (tr y).mp hy
      unfold axialBox at this
      omega
    -- A flat finite row cannot have degree at least two at its left end.
    obtain ⟨x₀,h₀,min₀⟩ := exists_min_image X (fun q => (v.map.symm q).1) s.joined.ne
    obtain ⟨z₀,rfl⟩ := v.map.surjective x₀
    have low := s.min_degree h₀
    have sub : link X (v.map z₀) ⊆ {v.map (z₀+(1,0))-v.map z₀} := by
      intro u hu
      obtain ⟨w,hw⟩ := v.map.surjective (v.map z₀+u)
      have hmem : v.map w ∈ X := hw.symm ▸ (mem_link.mp hu).2
      have pos := eq w hmem
      have sz := eq z₀ h₀
      have front := min₀ _ hmem
      simp only [Equiv.symm_apply_apply] at front
      have adj : Adj z₀ w := (v.adj z₀ w).mp (by
        rw [hw,Adj,add_sub_cancel_left]; exact (mem_link.mp hu).1)
      have right : w = z₀+(1,0) := by
        simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,
          Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at adj ⊢
        omega
      rw [mem_singleton,← right,hw,add_sub_cancel_left]
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  let p := min b (h+c)-t+1
  let L := max a (l+c+1)-t
  let R := min b (h+c+1)-t+1
  have rows : ∀ z, v.map z ∈ X ↔ rowSites p L R z := by
    intro z
    rw [tr]
    simp only [axialBox,rowSites,p,L,R,t]
    omega
  have left : 0 ≤ L ∧ L ≤ 1 := by unfold L t; omega
  have right : p ≤ R ∧ R ≤ p+1 := by unfold p R; omega
  refine ⟨v,p,L,R,left,right,?_,rows⟩
  by_contra bad
  apply not_small big v
  intro z hz
  have := (rows z).mp hz
  unfold rowSites at this
  omega

end TriAPX
