module
public import TriAPX.Compression

/-! A failing extension of a good word has a bad suffix. For
fixed length and fixed diagram its right mask can be deleted. -/
@[expose] public section
namespace TriAPX.Code
open Finset

def spoil (a n : ℕ) (D : Pairs) : Finset (Tile n) :=
  univ.filter fun x => cut x a ∈ good a ∧ n-a ≤ 16*D.card ∧ Fits x x D ∧
    ∃ b ∈ range n, ∀ e ∈ D, e.1 < b ∧ b ≤ e.2

def losses (a n : ℕ) := (diagrams (Ico a n)).biUnion (spoil a n)

variable {n a : ℕ} {D : Pairs}

theorem spoil_recover (hd : D ∈ diagrams (Ico a n)) : Recover (spoil a n D) D := by
  intro x hx y hy eq
  obtain ⟨_,_,fit,b,_,sides⟩ := (mem_filter.mp hx).2
  have fit' := (mem_filter.mp hy).2.2.2.1
  funext i
  rw [← read_at x i,← read_at y i]
  by_cases t : i.val ∈ D.image Prod.snd
  · obtain ⟨e,he,hi⟩ := mem_image.mp t
    rw [← hi,← fit e he,← fit' e he]
    apply eq _ (mem_Ico.mp (members hd he).1).2
    intro u
    obtain ⟨d,h,ed⟩ := mem_image.mp u
    have := (sides e he).1
    have := (sides d h).2
    omega
  exact eq i.val i.isLt t

theorem loss_bound (a n : ℕ) :
    (losses a n).card ≤ (good a).card * (2^242)^(n-a) := by
  refine compress_all (b := 240) (spoil a n) ?_ (fun _ _ _ hx => (mem_filter.mp hx).2.1)
    (fun _ hd => spoil_recover hd)
  intro D _ nz
  obtain ⟨x,hx⟩ := nz
  have := (mem_filter.mp hx).2.2.1
  omega

def extensions (n : ℕ) : Finset (Tile (n+1)) :=
  univ.filter fun x => cut x n ∈ good n

theorem extension_cover (n : ℕ) :
    extensions n ⊆ good (n+1) ∪ (range (n+1)).biUnion (fun a => losses a (n+1)) := by
  intro x hx
  have old := (mem_filter.mp hx).2
  by_cases t : x ∈ good (n+1)
  · exact mem_union_left _ t
  have bad : ¬Pass x := fun e => t (mem_filter.mpr ⟨mem_univ _,e⟩)
  unfold Pass at bad
  push Not at bad
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,M,dm,sides,fit,large⟩ := bad
  have cn := mem_range.mp hc
  have eq : c = n+1 := by
    by_contra ne
    have v : Pass (cut x n) := (mem_filter.mp old).2
    apply (not_lt.mpr large)
    refine v a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
      c (mem_range.mpr (by omega)) ab bc M dm sides ?_
    intro e he
    have p := members dm he
    simp only [mem_Ico] at p
    rw [read_cut (by omega),read_cut (by omega)]
    exact fit e he
  subst c
  have an := Nat.le_of_lt_succ (mem_range.mp ha)
  have pre := prefix_good old an
  rw [cut_cut an] at pre
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
    ⟨M,dm,mem_filter.mpr ⟨mem_univ _,pre,large,fit,b,hb,sides⟩⟩⟩)

theorem extension_size (n : ℕ) : (good n).card * q ≤ (extensions n).card := by
  let f (z : Tile n × Sym) : Tile (n+1) :=
    fun i => if h : i.val < n then z.1 ⟨i.val,h⟩ else z.2
  have eq (z : Tile n × Sym) : cut (f z) n = z.1 := by
    funext i
    simp [cut,read,f,i.isLt,Nat.lt_succ_of_lt i.isLt]
  have last (z : Tile n × Sym) : f z ⟨n,by omega⟩ = z.2 := by simp [f]
  have inj : Function.Injective f := by
    intro x y h
    apply Prod.ext
    · exact (eq x).symm.trans ((congrArg (fun u => cut u n) h).trans (eq y))
    rw [←last,←last y,h]
  have t : (good n ×ˢ (univ : Finset Sym)).card ≤ (extensions n).card := by
    refine card_le_card_of_injOn f ?_ inj.injOn
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(eq z).symm ▸ (mem_product.mp hz).1⟩
  rw [card_product,card_univ,Fintype.card_fin] at t
  exact t

end TriAPX.Code
