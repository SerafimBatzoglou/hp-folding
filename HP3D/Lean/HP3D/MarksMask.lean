module

public import HP3D.FlagsMask

/-! Encode a physical star, including the exact loss. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper Search Finset

variable {w : Word} (f : Fold w) (x : Site)

def opp := dirs.filter fun p => f.Opp x (x+p)
def marked := dirs.filter fun p => x+p ∈ f.marks x

theorem opp_sub : opp f x ⊆ dirs := filter_subset _ _
theorem marked_sub : marked f x ⊆ dirs := filter_subset _ _
theorem mark_opp : marked f x ⊆ opp f x := by
  intro p h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,(f.mem_opps.mp (f.marks_subset x b)).2⟩

theorem black_opp (hx : x ∈ f.black) : opp f x = white f.black x := by
  simp [opp,Fold.Opp,hx,white]

theorem marked_eq : (marked f x).image (x+·) = f.marks x := by
  ext y
  constructor
  · rintro h
    obtain ⟨_,a,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp a).2
  intro h
  have e := mem_star.mpr (f.mem_opps.mp (f.marks_subset _ h)).1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp e
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩

theorem mark_card : (marked f x).card = (f.marks x).card := by
  rw [← marked_eq,card_image_of_injective _ (add_right_injective _)]

theorem cover_card (p : Site) :
    (f.covered x (x+p)).card = (opp f x ∩ crown p).card := by
  rw [Fold.covered,Fold.opps,filter_filter,FccHP.card_map]
  congr 1
  ext q
  simp only [opp,crown,mem_inter,mem_filter,Touch,Adj,add_right_inj,add_sub_add_left_eq_sub]
  tauto

def charge (o m : ℕ) :=
  (compass.map fun p => if bit m p = 1 then count (o &&& code (crown p)) else 0).sum

theorem charge_spec : charge (code (opp f x)) (code (marked f x)) = f.credit x := by
  rw [charge,← List.sum_toFinset _ (show compass.Nodup by decide),
    show compass.toFinset = dirs by decide +kernel,
    Fold.credit,← marked_eq,sum_image (add_right_injective x).injOn]
  conv_rhs => rw [marked,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [bit_spec _ hp,← code_inter,count_spec (inter_subset_left.trans (opp_sub _ _)),cover_card]
  by_cases h : p ∈ marked f x
  · simp [h,(mem_filter.mp h).2]
  have n : x+p ∉ f.marks x := fun a => h (mem_filter.mpr ⟨hp,a⟩)
  simp [n,h]

def debt (o m : ℕ) := count o + (if count m = 2 then 3 else 0) - charge o m

theorem debt_spec : debt (code (opp f x)) (code (marked f x)) = f.loss x := by
  rw [debt,charge_spec,count_spec (opp_sub _ _),count_spec (marked_sub _ _),mark_card,
    Fold.loss,Fold.extra,Fold.opps,FccHP.card_map]
  rfl

theorem mark_eq {p : Site} (hp : p ∈ dirs) :
    bit (code (marked f x)) p = mark f x (x+p) := by
  simp [bit_spec _ hp,marked,hp,mark]

theorem tone_eq {p : Site} (hp : p ∈ dirs) :
    tone f (x+p) = if tone f x = 0 then bit (code (opp f x)) p else 1-bit (code (opp f x)) p := by
  by_cases a : x ∈ f.black <;> by_cases b : x+p ∈ f.black <;>
    simp [tone,bit_spec _ hp,opp,hp,Fold.Opp,a,b]

end HP3D.Mask
