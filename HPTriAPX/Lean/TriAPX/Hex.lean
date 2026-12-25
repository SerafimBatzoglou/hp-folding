module
public import TriAPX.Cuts

/-! Count every lattice point satisfying the six axial bounds. The
widths and the two cut depths retain the original translation. -/
@[expose] public section
namespace TriAPX
open Finset

structure Hex where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  l : ℤ
  h : ℤ

namespace Hex
variable (B : Hex)

def Tight (X : Finset Site) := Bounds X B.a B.b B.c B.d B.l B.h

def u := B.b-B.a
def v := B.d-B.c
def w := B.h-B.l
def cut₁ := B.l-B.a+B.d
def cut₂ := B.b-B.c-B.h
def total := B.u+B.v+B.w

def rect := Icc B.a B.b ×ˢ Icc B.c B.d
def sites := B.rect.filter fun z => B.l ≤ z.1-z.2 ∧ z.1-z.2 ≤ B.h
def first := B.rect.filter fun z => z.1-z.2 < B.l
def last := B.rect.filter fun z => B.h < z.1-z.2

theorem mem {z : Site} :
    z ∈ B.sites ↔ axialBox B.a B.b B.c B.d B.l B.h z := by
  simp only [sites,rect,mem_filter,mem_product,mem_Icc,axialBox,and_assoc]

theorem exists_tight {X : Finset Site} (h : X.Nonempty) :
    ∃ B : Hex, B.Tight X := by
  obtain ⟨a,b,c,d,l,v,t⟩ := bounds_exist h
  exact ⟨⟨a,b,c,d,l,v⟩,t⟩

theorem widths : B.cut₁+B.cut₂ = B.u+B.v-B.w := by
  unfold cut₁ cut₂ u v w
  omega

variable {B} {X : Finset Site}

theorem Tight.cover (t : B.Tight X) : X ⊆ B.sites :=
  fun _ hx => (B.mem).mpr (Bounds.member t hx)

structure Valid (B : Hex) : Prop where
  horizontal : 0 ≤ B.u
  vertical : 0 ≤ B.v
  diagonal : 0 ≤ B.w
  one : 0 ≤ B.cut₁ ∧ B.cut₁ ≤ B.u ∧ B.cut₁ ≤ B.v
  two : 0 ≤ B.cut₂ ∧ B.cut₂ ≤ B.u ∧ B.cut₂ ≤ B.v

theorem Tight.valid (t : B.Tight X) : B.Valid := by
  obtain ⟨x,hx,ex⟩ := t.horizontal.2.1
  obtain ⟨y,hy,ey⟩ := t.horizontal.2.2
  obtain ⟨z,hz,ez⟩ := t.vertical.2.1
  obtain ⟨r,hr,er⟩ := t.vertical.2.2
  obtain ⟨s,hs,es⟩ := t.diagonal.2.1
  obtain ⟨p,hp,ep⟩ := t.diagonal.2.2
  change s.1-s.2 = B.l at es
  change p.1-p.2 = B.h at ep
  have := Bounds.member t hx
  have := Bounds.member t hy
  have := Bounds.member t hz
  have := Bounds.member t hr
  have := Bounds.member t hs
  have := Bounds.member t hp
  constructor <;> simp only [u,v,w,cut₁,cut₂] <;> omega

theorem Valid.first_count (t : B.Valid) : B.first.card = (wedge B.cut₁).card := by
  have cap := t.one
  simp only [cut₁,u,v] at cap
  refine card_bij (fun z _ => (z.1-B.a,B.d-z.2)) ?_ ?_ ?_
  · intro z hz
    simp only [first,rect,mem_filter,mem_product,mem_Icc] at hz
    simp only [in_wedge,cut₁]
    omega
  · intro x _ y _ eq
    simp only [Prod.ext_iff] at eq ⊢
    omega
  intro z hz
  refine ⟨(B.a+z.1,B.d-z.2),?_,?_⟩
  · simp only [in_wedge,cut₁] at hz
    simp only [first,rect,mem_filter,mem_product,mem_Icc]
    omega
  simp only [Prod.ext_iff]
  omega

theorem Valid.last_count (t : B.Valid) : B.last.card = (wedge B.cut₂).card := by
  have cap := t.two
  simp only [cut₂,u,v] at cap
  refine card_bij (fun z _ => (B.b-z.1,z.2-B.c)) ?_ ?_ ?_
  · intro z hz
    simp only [last,rect,mem_filter,mem_product,mem_Icc] at hz
    simp only [in_wedge,cut₂]
    omega
  · intro x _ y _ eq
    simp only [Prod.ext_iff] at eq ⊢
    omega
  intro z hz
  refine ⟨(B.b-z.1,B.c+z.2),?_,?_⟩
  · simp only [in_wedge,cut₂] at hz
    simp only [last,rect,mem_filter,mem_product,mem_Icc]
    omega
  simp only [Prod.ext_iff]
  omega

theorem Valid.partition (t : B.Valid) :
    B.sites.card + (B.first.card + B.last.card) = B.rect.card := by
  have dh : B.l ≤ B.h := sub_nonneg.mp t.diagonal
  have d : Disjoint B.first B.last := by
    apply disjoint_left.mpr
    intro z hz hy
    have := (mem_filter.mp hz).2
    have := (mem_filter.mp hy).2
    omega
  have j : Disjoint B.sites (B.first ∪ B.last) := by
    apply disjoint_left.mpr
    intro z hz hy
    have := (mem_filter.mp hz).2
    rcases mem_union.mp hy with h|h <;> have := (mem_filter.mp h).2 <;> omega
  have eq : B.sites ∪ (B.first ∪ B.last) = B.rect := by
    ext z
    by_cases hz : z ∈ B.rect <;> simp [sites,first,last,hz]; omega
  rw [←card_union_of_disjoint d,←card_union_of_disjoint j,eq]

theorem Valid.area (t : B.Valid) :
    2 * (B.sites.card : ℤ) =
    2*(B.u+1)*(B.v+1)-B.cut₁*(B.cut₁+1)-B.cut₂*(B.cut₂+1) := by
  have p := t.partition
  rw [t.first_count,t.last_count,rect,card_product,Int.card_Icc,Int.card_Icc] at p
  have a := congrArg (fun n : ℕ => (n : ℤ)) p
  have x : B.b+1-B.a = B.u+1 := by unfold u; omega
  have y : B.d+1-B.c = B.v+1 := by unfold v; omega
  simp only [Int.natCast_add,Int.natCast_mul,x,y,
    Int.toNat_of_nonneg (by have := t.horizontal; show 0 ≤ B.u+1; omega),
    Int.toNat_of_nonneg (by have := t.vertical; show 0 ≤ B.v+1; omega)] at a
  have := wedge_size t.one.1
  have := wedge_size t.two.1
  rw [mul_assoc]
  omega

end Hex
end TriAPX
