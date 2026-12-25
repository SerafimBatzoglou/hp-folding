module

public import FccHP.Rank

/-! A finite charging bound for all nonrich bends. The charges are
indexed by a starting bend and a distance from 0 through T. -/
@[expose] public section
namespace FccHP.Fold
open scoped Classical

variable {w : Word} {f : Fold w} {d p x : Site} {K T : ℕ} {b : Bool}

def Rich (f : Fold w) (K T : ℕ) (d x : Site) :=
  ∀ p, Lane d p → ∀ b : Bool, K ≤ f.ticks d p x b T

noncomputable def scarce (f : Fold w) (K T : ℕ) (d p : Site) (b : Bool) :=
  f.black.filter fun x => Lane d p ∧ f.BendAt d x ∧ f.Valid d p x T ∧ f.ticks d p x b T < K

theorem scarce_mem (a : x ∈ f.scarce K T d p b) :
    Lane d p ∧ f.BendAt d x ∧ f.Valid d p x T ∧ f.ticks d p x b T < K :=
  (Finset.mem_filter.mp a).2

theorem scarce_card (f : Fold w) (K T : ℕ) (d p : Site) (b : Bool) :
    (f.scarce K T d p b).card * (T+1) ≤ f.black.card * (2*K+1) := by
  let dom := f.scarce K T d p b ×ˢ Finset.range (T+1)
  let cod := f.black ×ˢ Finset.range (2*K+1)
  let send (a : Site × ℕ) := (f.trace d p a.1 a.2,f.rank d p a.1 a.2)
  have input {x : Site} {i : ℕ} (z : (x,i) ∈ dom) :
      f.BendAt d x ∧ f.Valid d p x i ∧ f.rank d p x i < 2*K+1 := by
    obtain ⟨l,r⟩ := Finset.mem_product.mp z
    obtain ⟨h,a,v,m⟩ := scarce_mem l
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp r)
    have v' := v.mono le
    have j := v'.rank_le h b
    have k := f.ticks_mono d p x b le
    have g := f.bit_bound p (f.trace d p x i) b
    simp only at j k m
    exact ⟨a,v',by omega⟩
  have bd : dom.card ≤ cod.card := by
    apply Finset.card_le_card_of_injOn send
    · rintro ⟨x,i⟩ z
      obtain ⟨_,v,g⟩ := input z
      exact Finset.mem_product.mpr ⟨(v i le_rfl).1,Finset.mem_range.mpr g⟩
    · rintro ⟨x,i⟩ z ⟨y,j⟩ t e
      obtain ⟨ax,u,_⟩ := input z
      obtain ⟨ay,v,_⟩ := input t
      have l := rank_unique ax ay u v (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact Prod.ext l.1 l.2
  simpa only [dom,cod,Finset.card_product,Finset.card_range] using bd

noncomputable def sparse (f : Fold w) (K T : ℕ) :=
  dirs.biUnion fun d => dirs.biUnion fun p =>
    f.scarce K T d p true ∪ f.scarce K T d p false

theorem BendAt.rich (a : f.BendAt d x) (c : f.Clean (25*(T+1)+5) x)
    (out : x ∉ f.sparse K T) : f.Rich K T d x := by
  intro p h b
  by_contra! m
  have e : x ∈ f.scarce K T d p b := Finset.mem_filter.mpr ⟨a.1,h,a,a.valid h c,m⟩
  apply out
  refine Finset.mem_biUnion.mpr ⟨d,h.normal,Finset.mem_biUnion.mpr ⟨p,h.up,?_⟩⟩
  cases b
  · exact Finset.mem_union_right _ e
  · exact Finset.mem_union_left _ e

theorem dirs_charge (s : Site → Finset Site) {a t : ℕ}
    (h : ∀ d, (s d).card * t ≤ a) : (dirs.biUnion s).card * t ≤ 12*a := by
  apply (Nat.mul_le_mul_right _ (Finset.card_biUnion_le (s := dirs) (t := s))).trans
  rw [Finset.sum_mul]
  have bd := dirs.sum_le_card_nsmul (fun d => (s d).card*t) a (fun d _ => h d)
  simpa only [twelve,nsmul_eq_mul,Nat.cast_id] using bd

/-- All lane choices and both increment types. No generic-position
condition, exclusion of endpoints, or choice of a common chart is needed. -/
theorem sparse_bound (f : Fold w) (K T : ℕ) :
    (f.sparse K T).card * (T+1) ≤ 288 * ((hs w).card * (2*K+1)) := by
  have card : (hs w).card = f.black.card :=
    (Finset.card_image_of_injective _ f.unique).symm
  rw [card,show 288 = 12*12*2 by decide,Nat.mul_assoc,Nat.mul_assoc]
  unfold sparse
  apply dirs_charge
  intro d
  apply dirs_charge
  intro p
  apply (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add (f.scarce_card K T d p true) (f.scarce_card K T d p false)

end FccHP.Fold
