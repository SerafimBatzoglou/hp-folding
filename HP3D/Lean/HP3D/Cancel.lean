module

public import HP3D.Balance

/-! Two involutions. On the link of a single vertex we can pass
to the other tetrahedron on each edge. On the finite set of all
ordered tetrahedra meeting black we can change the base vertex. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Finset

namespace Trio

def back (t : Trio) : Trio := ⟨t.p,t.p-t.q,t.p-t.r⟩
def third (t : Trio) : Trio := ⟨t.r,t.q,t.p⟩
def base (t : Trio) : Trio := ⟨-t.p,t.q-t.p,t.r-t.p⟩

set_option maxHeartbeats 4000000 in
theorem moves : ∀ t ∈ bearings,
    t.p ∈ dirs ∧ t.q ∈ dirs ∧ t.r ∈ dirs ∧
    t.back ∈ bearings ∧ t.third ∈ bearings ∧ t.base ∈ bearings := by decide +kernel

end Trio

variable {w : Word} (f : Fold w)

/-- The transfer cancels even before summing over base sites. -/
theorem send_sum (x : Site) :
    (∑ t ∈ bearings, (send f x (x+t.p) (x+t.q) (x+t.r) +
      send f x (x+t.q) (x+t.p) (x+t.r) + send f x (x+t.r) (x+t.p) (x+t.q))) = 0 := by
  let g := fun t : Trio => send f x (x+t.p) (x+t.q) (x+t.r)
  have h₁ : (∑ t ∈ bearings, g t) = ∑ t ∈ bearings, -g t := by
    have hm := fun t ht => (Trio.moves t ht).2.2.2.1
    have hh (t : Trio) (_ : t ∈ bearings) : t.back.back = t := by simp [Trio.back]
    refine sum_nbij' Trio.back Trio.back hm hm hh hh ?_
    intro t _
    change g t = -send f x (x+t.p) (x+(t.p-t.q)) (x+(t.p-t.r))
    rw [show x+(t.p-t.q) = x+(x+t.p)-(x+t.q) by abel,
      show x+(t.p-t.r) = x+(x+t.p)-(x+t.r) by abel,send_anti,neg_neg]
  rw [sum_neg_distrib] at h₁
  have h₂ : (∑ t ∈ bearings, send f x (x+t.q) (x+t.p) (x+t.r)) = ∑ t ∈ bearings, g t := by
    have hm := fun t ht => (Trio.correct t ht).reverse
    exact sum_nbij' Trio.flip Trio.flip hm hm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have h₃ : (∑ t ∈ bearings, send f x (x+t.r) (x+t.p) (x+t.q)) = ∑ t ∈ bearings, g t := by
    have hm := fun t ht => (Trio.moves t ht).2.2.2.2.1
    exact sum_nbij' Trio.third Trio.third hm hm (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => send_sym f _ _ _ _)
  rw [sum_add_distrib,sum_add_distrib,h₂,h₃]
  change (∑ t ∈ bearings, g t) + _ + _ = 0
  omega

def meets (u v a b : Site) := 0 < tone f u + tone f v + tone f a + tone f b

instance (u v a b : Site) : Decidable (meets f u v a b) := by unfold meets; infer_instance

def cells : Finset Flag :=
  (f.support ×ˢ bearings).filter fun z =>
    meets f z.1 (z.1+z.2.p) (z.1+z.2.q) (z.1+z.2.r)

private theorem touching (x : Site) (t : Trio) (ht : t ∈ bearings)
    (h : meets f x (x+t.p) (x+t.q) (x+t.r)) : x ∈ f.support := by
  by_cases hx : x ∈ f.black
  · exact f.black_subset hx
  by_contra n
  have no (p : Site) (hp : p ∈ dirs) : x+p ∉ f.black := by
    intro y
    exact n (f.left_mem (f.mem_opps.mpr ⟨adj_add hp x,fun e => hx (e.mpr y)⟩))
  obtain ⟨a,b,c,_⟩ := Trio.moves t ht
  simp [meets,tone,hx,no t.p a,no t.q b,no t.r c] at h

theorem mem_cells (x : Site) (t : Trio) :
    (x,t) ∈ cells f ↔ t ∈ bearings ∧ meets f x (x+t.p) (x+t.q) (x+t.r) := by
  simp only [cells,mem_filter,mem_product]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨touching f x t a b,a⟩,b⟩⟩

def changeBase (z : Flag) : Flag := (z.1+z.2.p,z.2.base)

theorem change_closed : ∀ z ∈ cells f, changeBase z ∈ cells f := by
  rintro ⟨x,t⟩ h
  obtain ⟨a,b⟩ := (mem_cells f x t).mp h
  refine (mem_cells f _ _).mpr ⟨(Trio.moves _ a).2.2.2.2.2,?_⟩
  simp only [Trio.base,meets,add_neg_cancel,add_zero,add_assoc,add_sub_cancel] at *
  omega

theorem change_twice (z : Flag) : changeBase (changeBase z) = z := by
  rcases z with ⟨x,t⟩
  simp [changeBase,Trio.base]

abbrev Fee := Site → Site → Site → Site → ℤ

def total (g : Fee) :=
  ∑ z ∈ cells f, g z.1 (z.1+z.2.p) (z.1+z.2.q) (z.1+z.2.r)

theorem rebase (g : Fee) :
    total f (fun u v a b => g v u a b) = total f g := by
  refine sum_nbij' changeBase changeBase (change_closed f) (change_closed f)
    (fun z _ => change_twice z) (fun z _ => change_twice z) ?_
  intro z _
  simp only [changeBase,Trio.base,add_assoc,add_neg_cancel,add_zero,add_sub_cancel]

theorem flip_total (g : Fee) :
    total f (fun u v a b => g u a v b) = total f g := by
  let flip := fun z : Flag => (z.1,z.2.flip)
  have hm : ∀ z ∈ cells f, flip z ∈ cells f := by
    rintro ⟨x,t⟩ h
    obtain ⟨a,b⟩ := (mem_cells f x t).mp h
    refine (mem_cells f _ _).mpr ⟨(Trio.correct _ a).reverse,?_⟩
    simp only [Trio.flip,meets] at *
    omega
  exact sum_nbij' flip flip hm hm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem last_total (g : Fee) :
    total f (fun u v a b => g u v b a) = total f g := by
  let last := fun z : Flag => (z.1,Trio.mk z.2.p z.2.r z.2.q)
  have hm : ∀ z ∈ cells f, last z ∈ cells f := by
    rintro ⟨x,t⟩ h
    obtain ⟨a,b⟩ := (mem_cells f x t).mp h
    have s := (Trio.correct _ ((Trio.moves _ (Trio.correct _ a).reverse).2.2.2.2.1)).reverse
    refine (mem_cells f _ _).mpr ⟨s,?_⟩
    simp only [Trio.flip,Trio.third,meets] at *
    omega
  exact sum_nbij' last last hm hm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem total_nonneg (g : Fee) (h : ∀ u v a b, 0 ≤
    g u v a b + g v u a b + g a u v b + g b u v a) : 0 ≤ total f g := by
  have t : 0 ≤ total f g + total f (fun u v a b => g v u a b) +
      total f (fun u v a b => g a u v b) + total f (fun u v a b => g b u v a) := by
    simp only [total,← sum_add_distrib]
    exact sum_nonneg fun _ _ => h _ _ _ _
  have q := flip_total f (fun u v a b => g v u a b)
  have r := last_total f (fun u v a b => g a u v b)
  rw [r,q,rebase f g] at t
  omega

def cost (x : Site) (t : Trio) :=
  cornerB f x (x+t.p) (x+t.q) (x+t.r) + cornerC f x (x+t.p) (x+t.q) (x+t.r)

theorem cancellation : 0 ≤ ∑ x ∈ f.support, ∑ t ∈ bearings, cost f x t := by
  have hb := total_nonneg f (netB f) (fourB f)
  have hc := total_nonneg f (cornerC f) (fourC f)
  let g : Flag → ℤ := fun z =>
    netB f z.1 (z.1+z.2.p) (z.1+z.2.q) (z.1+z.2.r) +
    cornerC f z.1 (z.1+z.2.p) (z.1+z.2.q) (z.1+z.2.r)
  have e : (∑ z ∈ cells f, g z) = ∑ z ∈ f.support ×ˢ bearings, g z := by
    apply sum_subset (filter_subset _ _)
    rintro ⟨x,t⟩ a b
    have h : ¬meets f x (x+t.p) (x+t.q) (x+t.r) :=
      fun e => b (mem_filter.mpr ⟨a,e⟩)
    unfold meets at h
    dsimp only [g]
    rw [offB f (by omega),monoC f (by omega) (by omega) (by omega),add_zero]
  have q : 0 ≤ ∑ z ∈ cells f, g z := by
    simp only [g,sum_add_distrib]
    exact add_nonneg hb hc
  rw [e,sum_product] at q
  simpa only [g,netB,cost,sum_add_distrib,sum_sub_distrib,show ∀ x : Site,
      (∑ t ∈ bearings, send f x (x+t.p) (x+t.q) (x+t.r)) +
      (∑ t ∈ bearings, send f x (x+t.q) (x+t.p) (x+t.r)) +
      (∑ t ∈ bearings, send f x (x+t.r) (x+t.p) (x+t.q)) = 0 from
        fun x => by simpa only [sum_add_distrib] using send_sum f x,sub_zero] using q

def LocalPrice : Prop := ∀ {w : Word} (f : Fold w) (x : Site),
  24*(if x ∈ f.black then load (white f.black x) (f.marks x).card else 0) +
    ∑ t ∈ bearings, cost f x t ≤ 17856*(f.loss x : ℤ)

theorem aggregate_of_local (localPrice : LocalPrice) : Aggregate := by
  intro w f
  have h := sum_le_sum (s := f.support) (fun x _ => localPrice f x)
  have e : f.support.filter (· ∈ f.black) = f.black := by
    ext x
    exact mem_filter.trans ⟨fun i => i.2,fun i => ⟨f.black_subset i,i⟩⟩
  rw [sum_add_distrib,← mul_sum,← sum_filter,e,← mul_sum,← Nat.cast_sum] at h
  have p := cancellation f
  unfold Fold.deficit
  omega

theorem after_cells (l : LocalPrice) (lower : Homogeneous) : ThreeQuarters :=
  remaining (aggregate_of_local l) lower

end HP3D.Upper
