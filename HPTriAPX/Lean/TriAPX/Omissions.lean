module
public import TriAPX.Bands

/-! Minimize the drop on each band's intersection with the filled disk.
If the minimum is k then every site of each of the top k layers is
missing. The minimum is attained on the rim. -/
@[expose] public section
namespace TriAPX.Stops
open Finset
variable {C : Circuit} {E R d w : ℤ} (W : Stops C R d)

noncomputable def missed (w : ℤ) (p : Ray × Bool) := W.band w p \ C.disk

theorem climb (i : Ray) (x k : ℤ) : Adj (W.cell i x k) (W.cell i x (k-1)) := by
  have h : W.cell i x (k-1) - W.cell i x k = vec (W.dir i) := by
    simp only [cell,grid,rayPoint,Prod.ext_iff,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub]
    constructor <;> ring
  rw [Adj,h]
  exact (normal_step _).1

variable (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem layers {p : Ray × Bool} {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ d+1)
    (low : ∀ z ∈ W.band w p ∩ C.disk, t ≤ W.depth p.1 z) :
    ((columns R w p.2).card : ℤ)*t ≤ (W.missed w p).card := by
  let T := columns R w p.2 ×ˢ Ico 0 t
  have h : T.card ≤ (W.missed w p).card := by
    refine card_le_card_of_injOn (s := T) (t := W.missed w p)
      (fun a : ℤ × ℤ => W.cell p.1 a.1 a.2) ?_ (fun _ _ _ _ e => W.distinct_cells s per p.1 e)
    rintro ⟨x,k⟩ hx
    obtain ⟨l,r⟩ := mem_product.mp (show (x,k) ∈ T from hx)
    obtain ⟨a,b⟩ := mem_Ico.mp r
    have hb : W.cell p.1 x k ∈ W.band w p := W.mem_band.mpr ⟨x,l,k,a,by omega,rfl⟩
    refine mem_sdiff.mpr ⟨hb,fun hz => ?_⟩
    have h := low _ (mem_inter.mpr ⟨hb,hz⟩)
    rw [(W.cell_coords s per _ _ _).1] at h
    omega
  have h' := Int.ofNat_le.mpr h
  simpa only [T,card_product,Int.card_Ico,sub_zero,Int.natCast_mul,Int.toNat_of_nonneg lo] using h'

theorem minimum_rim {p : Ray × Bool} {z : Site} (hz : z ∈ W.band w p ∩ C.disk)
    (best : ∀ y ∈ W.band w p ∩ C.disk, W.depth p.1 z ≤ W.depth p.1 y) : z ∈ C.rim := by
  obtain ⟨hb,hd⟩ := mem_inter.mp hz
  obtain ⟨x,hx,k,_,hi,rfl⟩ := W.mem_band.mp hb
  by_contra no
  have next := C.sealed _ hd no _ (W.climb p.1 x k)
  have h := W.depth_nonneg p.1 next
  rw [(W.cell_coords s per _ _ _).1] at h
  have b : W.cell p.1 x (k-1) ∈ W.band w p :=
    W.mem_band.mpr ⟨x,hx,k-1,h,by omega,rfl⟩
  have a := best _ (mem_inter.mpr ⟨b,next⟩)
  rw [(W.cell_coords s per _ _ _).1,(W.cell_coords s per _ _ _).1] at a
  omega

variable (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (m : Margin R d w)
include mass m

theorem total_missed :
    ∑ p, ((W.missed w p).card : ℤ) ≤ (C.box.sites \ C.disk).card := by
  have bal := (C.dense per mass).balanced s
  have h : (↑(univ : Finset (Ray × Bool)) : Set (Ray × Bool)).PairwiseDisjoint (W.missed w) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro z hp hq
    exact ne (W.bands_disjoint s per bal m (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1)
  rw [←Nat.cast_sum,←card_biUnion h]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz
  obtain ⟨hb,no⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨(W.separation s per bal m hb).1,no⟩

theorem best_end (p : Ray × Bool) : ∃ z ∈ W.band w p, z ∈ C.rim ∧
    ((columns R w p.2).card : ℤ)*W.depth p.1 z ≤ (W.missed w p).card := by
  have ne : (W.band w p ∩ C.disk).Nonempty := by
    by_contra empty
    have a := W.layers s per (p := p) (w := w) (t := d) m.pos.le (by omega)
      (fun z hz => (empty ⟨z,hz⟩).elim)
    have q := single_le_sum (f := fun i => ((W.missed w i).card : ℤ))
      (fun i _ => Int.natCast_nonneg _) (mem_univ p)
    have t := (a.trans q).trans (W.total_missed s per mass m)
    have b := mul_lt_mul_of_pos_right (m.width p.2).2 m.pos
    linarith only [b,t,(C.dense per mass).missing s,s.upper]
  obtain ⟨z,hz,low⟩ := exists_min_image _ (W.depth p.1) ne
  have hb := (mem_inter.mp hz).1
  refine ⟨z,hb,W.minimum_rim s per hz low,W.layers s per
    (W.depth_nonneg _ (mem_inter.mp hz).2) ?_ low⟩
  obtain ⟨x,_,k,_,hi,rfl⟩ := W.mem_band.mp hb
  rw [(W.cell_coords s per _ _ _).1]
  omega

end TriAPX.Stops
