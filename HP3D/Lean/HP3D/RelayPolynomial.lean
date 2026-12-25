module

public import HP3D.LongPolynomial

/-! The transfer and shifted bypass products on all three depths. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Relay
open Poly

def items := [2,3,4]
def transfer (n : ℕ) (i : Bool) := Poly.bonus i (base n) (base n+1) (some (base n+2))

theorem by_depth {n : ℕ} (h : n ∈ Transfer.depths) :
    n = 2 ∨ n = 3 ∨ n = 4 := by
  simpa only [Transfer.depths,mem_insert,mem_singleton] using h

theorem transfer_eq (L : Limit) :
    Poly.value (counts L) (pack items transfer) =
      Poly.total (fun i => 5 * Transfer.total L.rate i) := by
  apply pack_eq _ _ _ Transfer.depths 5 (fun n i => Transfer.product n L.rate i)
    (by decide +kernel) (by decide +kernel)
  intro n h i
  have a : freq L.rate i (Transfer.source n) = counts L i (base n) := by
    apply identifies
    · rw [← source_read]
      rcases by_depth h with rfl|rfl|rfl <;> rfl
    rcases by_depth h with rfl|rfl|rfl <;> decide
  have b : freq L.rate (!i) (Transfer.middleAt n) = counts L (!i) (base n+1) := by
    apply identifies
    · rw [← middle_read]
      rcases by_depth h with rfl|rfl|rfl <;> rfl
    rcases by_depth h with rfl|rfl|rfl <;> decide
  have c : freq L.rate i (Transfer.farAt n) = counts L i (base n+2) := by
    apply identifies
    · rw [← far_read]
      rcases by_depth h with rfl|rfl|rfl <;> rfl
    rcases by_depth h with rfl|rfl|rfl <;> decide
  rw [transfer,bonus_eq,Transfer.product,tripleCost,pairCost,a,b,c]
  rfl

def moves : List Bypass.Code := [(2,false),(2,true),(3,false),(3,true),(4,false),(4,true)]
def terms (c : Bypass.Code) (i : Bool) : Polynomial :=
  let k := shifted c.1
  let p := [(i,req c),(!i,req c+2)]
  let t := p ++ [(!i,k+4)]
  [(12,t),(4,p ++ [(!i,k+5)]),(4,t ++ [(i,287)]),(4,t ++ [(!i,286)])]

theorem bypass_eq (L : Limit) :
    Poly.value (counts L) (pack moves terms) =
      Poly.total (Bypass.total L.rate) := by
  have v := pack_eq (counts L) moves terms Bypass.codes 1
    (fun c i => Bypass.part c L.rate i) (by decide +kernel) (by decide +kernel)
  simp only [one_mul] at v
  apply v
  intro c hc i
  have h := by_depth (mem_product.mp hc).1
  have a : freq L.rate i (Bypass.request c) = counts L i (req c) := by
    apply identifies
    · rw [← ask_read]
      obtain ⟨n,b⟩ := c
      change n = 2 ∨ n = 3 ∨ n = 4 at h
      rcases h with rfl|rfl|rfl <;> cases b <;> rfl
    unfold req shifted; have := Bool.toNat_le c.2; omega
  have b : freq L.rate (!i) (Bypass.availableAt c) = counts L (!i) (req c+2) := by
    apply identifies
    · rw [← offer_read]
      obtain ⟨n,b⟩ := c
      change n = 2 ∨ n = 3 ∨ n = 4 at h
      rcases h with rfl|rfl|rfl <;> cases b <;> rfl
    unfold req shifted; have := Bool.toNat_le c.2; omega
  have e : freq L.rate (!i) (Transfer.upstream c.1) = counts L (!i) (shifted c.1+4) := by
    apply identifies
    · rw [← up_read]
      rcases h with p|p|p <;> rw [p] <;> rfl
    unfold shifted; omega
  have f : freq L.rate (!i) (Bypass.upperMask c.1) = counts L (!i) (shifted c.1+5) := by
    apply identifies
    · rw [← upper_read]
      rcases h with p|p|p <;> rw [p] <;> rfl
    unfold shifted; omega
  simp only [Bypass.part,Bypass.base,Bypass.weight3,pairCost,a,b,e,f,m286,m287]
  simp only [terms,Poly.value,mono,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,Int.cast_ofNat]
  ring

end Relay

end Mask
end Local
end
end HP3D.Profile
