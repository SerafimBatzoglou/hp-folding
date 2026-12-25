module
public import Ratio.Halo

/-! Remove a low-degree point without disconnecting its component.
A smallest piece attached through a single site contains no further cut. -/
@[expose] public section
namespace Ratio
open Finset
variable {X A : Finset Site} {v : Site}

def Attached (A X : Finset Site) (v : Site) : Prop :=
  A ⊆ X ∧ A.Nonempty ∧ v ∈ X ∧ v ∉ A ∧
    ∀ x ∈ A, ∀ y ∈ X, Adj x y → y ∈ A ∨ y = v

theorem separate (ne : X.Nonempty) (h : ¬ Joined X) :
    ∃ Y, Y ⊆ X ∧ Y.Nonempty ∧ Y ≠ X ∧ ClosedIn Y X := by
  have nc : ¬∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
      ∃ x ∈ X, x ∉ Y ∧ ∃ y ∈ Y, Adj x y := fun e => h ⟨ne,e⟩
  obtain ⟨Y,b⟩ := not_forall.mp nc
  obtain ⟨s,b⟩ := not_imp.mp b
  obtain ⟨ny,b⟩ := not_imp.mp b
  obtain ⟨neq,b⟩ := not_imp.mp b
  refine ⟨Y,s,ny,neq,?_⟩
  intro x hx y hy a
  by_contra hn
  exact b ⟨x,hx,hn,y,hy,a⟩

theorem separate_away (hv : v ∈ X) (h : ¬ Joined X) :
    ∃ Z, Z ⊆ X ∧ Z.Nonempty ∧ v ∉ Z ∧ ClosedIn Z X := by
  obtain ⟨Y,s,ny,he,cl⟩ := separate ⟨v,hv⟩ h
  by_cases m : v ∈ Y
  · have pos : (X \ Y).Nonempty := sdiff_nonempty.mpr (fun b => he (Subset.antisymm s b))
    refine ⟨_,sdiff_subset,pos,fun hv => (mem_sdiff.mp hv).2 m,?_⟩
    intro x hx y hy a
    have ⟨g,b⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨hx,fun k => b (cl y g x k a.symm)⟩
  exact ⟨Y,s,ny,m,cl⟩

theorem Attached.small_degree (h : Attached A X v) :
    ∃ x ∈ A, (link X x).card ≤ 4 := by
  let π : Site → ℤ := fun p => 2 * p.1 - p.2
  obtain ⟨x,hx,maxx⟩ := exists_max_image A π h.2.1
  let D := dirs.filter fun d => π d ≤ 0
  have size : D.card = 3 := by decide +kernel
  refine ⟨x,hx,?_⟩
  have sub : link X x ⊆ insert (v-x) D := by
    intro d hd
    obtain ⟨m,g⟩ := mem_link.mp hd
    have a : Adj x (x+d) := by simpa only [Adj,add_sub_cancel_left] using m
    rcases h.2.2.2.2 x hx (x+d) g a with ha|he
    · have b := maxx _ ha
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨m,?_⟩
      simp only [π,Prod.fst_add,Prod.snd_add] at b ⊢
      omega
    · exact mem_insert.mpr (.inl (by rw [← he,add_sub_cancel_left]))
  have := card_le_card sub
  have := card_insert_le (v-x) D
  omega

theorem Joined.peel (c : Joined X) (big : 1 < X.card) :
    ∃ x ∈ X, (link X x).card ≤ 4 ∧ Joined (X.erase x) := by
  classical
  let parts := X.powerset.filter fun A => ∃ v, Attached A X v
  have ne : parts.Nonempty := by
    obtain ⟨v,hv⟩ := c.ne
    have ny : (X.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv]; omega)
    refine ⟨X.erase v,mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _),
      v,erase_subset _ _,ny,hv,notMem_erase _ _,?_⟩⟩
    intro x _ y hy _
    exact or_iff_not_imp_right.mpr fun e => mem_erase.mpr ⟨e,hy⟩
  obtain ⟨A,ha,low⟩ := exists_min_image parts card ne
  obtain ⟨_,v,h⟩ := mem_filter.mp ha
  obtain ⟨x,hx,b⟩ := h.small_degree
  obtain ⟨s,_,hv,out,close⟩ := h
  have mx := s hx
  refine ⟨x,mx,b,?_⟩
  by_contra bad
  have mv : v ∈ X.erase x := mem_erase.mpr ⟨fun eq => out (eq.symm ▸ hx),hv⟩
  obtain ⟨Z,sub,nz,away,cl⟩ := separate_away mv bad
  have no : x ∉ Z := fun m => notMem_erase _ _ (sub m)
  have zx := sub.trans (erase_subset x X)
  obtain ⟨p,hp,po,y,hy,a⟩ := c.cross Z zx nz (fun e => no (e.symm ▸ mx))
  have eq : p = x := by
    by_contra n
    exact po (cl p (mem_erase.mpr ⟨n,hp⟩) y hy a)
  subst p
  have ay := (close x hx y (zx hy) a).resolve_right (fun e => away (e ▸ hy))
  have member : Z ∩ A ∈ parts := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_right.trans s), x,
      inter_subset_right.trans s, ⟨y,mem_inter.mpr ⟨hy,ay⟩⟩, mx,
      fun m => no (mem_inter.mp m).1, ?_⟩
    intro p mp q mq adj
    obtain ⟨pz,pa⟩ := mem_inter.mp mp
    by_cases e : q = x
    · exact Or.inr e
    have qz := cl q (mem_erase.mpr ⟨e,mq⟩) p pz adj.symm
    exact Or.inl (mem_inter.mpr ⟨qz,(close p pa q mq adj).resolve_right (fun f => away (f ▸ qz))⟩)
  have lt : Z ∩ A ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun e =>
    no (mem_inter.mp (show x ∈ Z ∩ A by rw [e]; exact hx)).1⟩
  exact (Nat.not_le_of_gt (card_lt_card lt)) (low _ member)

theorem Joined.halo_bound (c : Joined X) :
    (inside X).card + 2 * (halo X).card ≤ 8 * X.card + 6 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases big : 1 < X.card
    · obtain ⟨x,hx,d,conn⟩ := c.peel big
      have e := ih _ (erase_ssubset hx) conn
      have s : X.erase x ⊆ X := erase_subset _ _
      obtain ⟨z,_,out,y,hy,adj⟩ := c.cross _ s conn.ne (erase_ssubset hx).ne
      have eq : z = x := by
        by_contra n
        exact out (mem_erase.mpr ⟨n,by assumption⟩)
      subst z
      have q := weight_step hy adj ((card_le_card (link_mono s x)).trans d)
      rw [insert_erase hx,weight,weight] at q
      have := card_erase_of_mem hx
      omega
    · have := card_pos.mpr c.ne
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
      rw [inside_singleton,card_empty,card_singleton]
      have := halo_singleton x
      omega

end Ratio
