module
public import TriAPX.Growth

/-! Given fewer than 2^h words of length h, one more word avoids
every common subsequence of length at least h/64 with all of them. -/
@[expose] public section
namespace TriAPX.Code
open Finset

variable {h : ℕ}

def collide (x : Tile h) (D : Pairs) : Finset (Tile h) :=
  univ.filter fun y => h ≤ 64*D.card ∧ Fits x y D

def blocked (x : Tile h) : Finset (Tile h) :=
  (diagrams (Ico 0 h)).biUnion (collide x)

theorem fixed_source (x : Tile h) (D : Pairs) : Recover (collide x D) D := by
  intro y hy z hz eq
  have a := (mem_filter.mp hy).2.2
  have b := (mem_filter.mp hz).2.2
  funext i
  rw [← read_at y i,← read_at z i]
  by_cases t : i.val ∈ D.image Prod.snd
  · obtain ⟨d,hd,di⟩ := mem_image.mp t
    rw [←di,←a d hd,b d hd]
  exact eq i.val i.isLt t

theorem blocked_bound (x : Tile h) : (blocked x).card ≤ (2^254)^h := by
  have t := compress_all (a := 0) (b := 252) (P := univ) (collide x)
    (by
      intro D _ nz
      obtain ⟨y,hy⟩ := nz
      have := (mem_filter.mp hy).2.1
      omega)
    (fun _ _ _ _ => mem_univ _) (fun D _ => fixed_source x D)
  rw [no_prefix,one_mul,Nat.sub_zero] at t
  exact t

theorem unblocked {x y : Tile h} (t : y ∉ blocked x) : Apart x y := by
  intro D hd fit
  by_contra e
  have he : Ico 0 h = range h := by ext i; simp
  rw [←he] at hd
  exact t (mem_biUnion.mpr ⟨D,hd,mem_filter.mpr ⟨mem_univ _,le_of_not_gt e,fit⟩⟩)

def Fresh (B : Finset (Tile h)) (y : Tile h) := ∀ x ∈ B, Apart x y

instance (B : Finset (Tile h)) (y : Tile h) : Decidable (Fresh B y) := by
  unfold Fresh
  infer_instance

theorem extendible (B : Finset (Tile h)) (size : B.card < 2^h) : ∃ y, Fresh B y := by
  have bd := card_biUnion_le_card_mul B blocked ((2^254)^h) (fun x _ => blocked_bound x)
  have big : (B.biUnion blocked).card < (univ : Finset (Tile h)).card := by
    rw [all_size]
    apply lt_of_le_of_lt bd
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right size (Nat.pow_pos (by decide)))
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card big
  exact ⟨y,fun x hx => unblocked (fun hit => hy (mem_biUnion.mpr ⟨x,hx,hit⟩))⟩

end TriAPX.Code
