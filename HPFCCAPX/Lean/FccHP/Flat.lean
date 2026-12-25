module

public import FccHP.Nearby

/-! A boundary site in a bend-free region has one of eight triangular
patterns. These triangles reflect across every mixed edge. -/
@[expose] public section
namespace FccHP

def tilts : Finset Site :=
  {(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)}

def face (n x : Site) := (star x).filter fun y => dot (y-x) n = 2

variable {x y z t n d : Site}

theorem tilt_neg (h : n ∈ tilts) : -n ∈ tilts :=
  (show ∀ m ∈ tilts, -m ∈ tilts by decide +kernel) _ h

theorem tilt_levels (h : n ∈ tilts) (e : d ∈ dirs) :
    dot d n = -2 ∨ dot d n = 0 ∨ dot d n = 2 :=
  (show ∀ m ∈ tilts, ∀ u ∈ dirs, dot u m = -2 ∨ dot u m = 0 ∨ dot u m = 2
    by decide +kernel) _ h _ e

theorem face_mem : y ∈ face n x ↔ Adj x y ∧ dot (y-x) n = 2 := by
  simp only [face,Finset.mem_filter,mem_star]

theorem face_card (h : n ∈ tilts) (x : Site) : (face n x).card = 3 := by
  have test : ∀ m ∈ tilts, (dirs.filter fun u => dot u m = 2).card = 3 := by decide +kernel
  rw [face,card_map]
  simp only [add_sub_cancel_left]
  exact test _ h

set_option synthInstance.maxSize 2048 in
theorem Tet.face (a : Tet x y z t) : ∃ n ∈ tilts, FccHP.face n x = {y,z,t} := by
  have test : ∀ i ∈ dirs, ∀ j ∈ dirs, Adj i j → ∀ k ∈ dirs, Adj i k → Adj j k →
      ∃ m ∈ tilts, dot i m = 2 ∧ dot j m = 2 ∧ dot k m = 2 := by decide +kernel
  obtain ⟨m,l,b,c,g⟩ := test _ a.xy _ a.xa ((adj_sub x y z).mpr a.ya) _ a.xb
    ((adj_sub x y t).mpr a.yb) ((adj_sub x z t).mpr a.ab)
  refine ⟨m,l,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact face_mem.mpr ⟨a.xy,b⟩
    · exact face_mem.mpr ⟨a.xa,c⟩
    · exact face_mem.mpr ⟨a.xb,g⟩
  · rw [face_card l]; simp [Adj.ne a.ya,Adj.ne a.yb,Adj.ne a.ab]

theorem face_return (h : n ∈ tilts) (a : y ∈ face n x) (b : z ∈ face (-n) y) :
    z = x ∨ (Adj x z ∧ dot (z-x) n = 0) := by
  have test : ∀ m ∈ tilts, ∀ i ∈ dirs, dot i m = 2 → ∀ j ∈ dirs, dot j (-m) = 2 →
      j+i = 0 ∨ (j+i ∈ dirs ∧ dot (j+i) m = 0) := by decide +kernel
  obtain ⟨i,j⟩ := face_mem.mp a
  obtain ⟨k,l⟩ := face_mem.mp b
  have e := test _ h _ i j _ k l
  rwa [sub_add_sub_cancel,sub_eq_zero] at e

namespace Fold
variable {w : Word} {f : Fold w}

def Flat (f : Fold w) (n x : Site) := n ∈ tilts ∧ f.opps x = face n x

theorem Clear.flat (c : f.Clear x) (o : (f.opps x).Nonempty)
    (k : x ∈ f.black) (h : ¬ f.BendSite x) : ∃ n, f.Flat n x := by
  obtain ⟨y,b⟩ := o
  obtain ⟨z,m,l|⟨u,v,a,l⟩|l⟩ := c.types b
  · exact (h ⟨k,.inl (by rw [l,Finset.card_singleton])⟩).elim
  · obtain ⟨n,g,e⟩ := a.face
    exact ⟨n,g,l.trans e.symm⟩
  · exact (h ⟨k,.inr (by rw [l,fan_card (mark_adj m)])⟩).elim

theorem Flat.reflect (a : f.Flat n x) (o : y ∈ f.opps x) (g : (f.opps y).card ≤ 3) :
    f.Flat (-n) y := by
  have op := f.opps_symm o
  have sub : face (-n) y ⊆ f.opps y := by
    intro t ht
    have j := o
    rw [a.2] at j
    rcases face_return a.1 j ht with rfl|⟨l,k⟩
    · exact op
    refine f.mem_opps.mpr ⟨(face_mem.mp ht).1,?_⟩
    intro s
    have u : t ∈ f.opps x := f.mem_opps.mpr ⟨l,fun q => (f.mem_opps.mp o).2 (q.trans s.symm)⟩
    rw [a.2] at u
    have r := (face_mem.mp u).2
    omega
  refine ⟨tilt_neg a.1, (Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [face_card (tilt_neg a.1)]
  exact g

/-- A five-neighbor site, even when white, would expose a bend at its
black partner. The radius-one exclusion is needed here. -/
theorem Clean.degree_le_three (c : f.Clean 3 x)
    (h : ∀ t ∈ box 1 x, ¬ f.BendSite t) : (f.opps x).card ≤ 3 := by
  by_contra! l
  obtain ⟨y,o⟩ := Finset.card_pos.mp (show 0 < (f.opps x).card by omega)
  obtain ⟨u,m,a|⟨i,j,b,a⟩|a⟩ := c.clear.types o
  · rw [a,Finset.card_singleton] at l
    omega
  · have e : (f.opps x).card = 3 := by rw [a]; simp [Adj.ne b.ya,Adj.ne b.yb,Adj.ne b.ab]
    omega
  · have e := mark_adj m
    by_cases k : x ∈ f.black
    · exact h _ (box_refl _ _) ⟨k,.inr (by rw [a,fan_card e])⟩
    have g := (c.shift (s := 2) (adj_box e)).clear
    have one := (g.bend c.clear (adj_symm e)).mpr a
    have bu : u ∈ f.black := by
      by_contra i
      exact mark_opp m (iff_of_false k i)
    exact h _ (adj_box e) ⟨bu,.inl (by rw [one,Finset.card_singleton])⟩

theorem Flat.slide (a : f.Flat n x) (u : d ∈ dirs) (e : dot d n = 0)
    (c : f.Clean 4 x) (h : ∀ t ∈ box (1+1) x, ¬ f.BendSite t) :
    f.Same x (x+d) ∧ f.Flat n (x+d) := by
  have test : ∀ m ∈ tilts, ∀ i ∈ dirs, dot i m = 0 →
      ∃ p ∈ dirs, dot p m = 2 ∧ i-p ∈ dirs ∧ dot (i-p) (-m) = 2 := by decide +kernel
  obtain ⟨p,k,l,s,t⟩ := test _ a.1 _ u e
  have cap {y : Site} (b : Adj x y) : (f.opps y).card ≤ 3 :=
    (c.shift (s := 3) (adj_box b)).degree_le_three (fun _ m => h _ (box_add (adj_box b) m))
  have o : x+p ∈ f.opps x := by
    rw [a.2,face_mem,add_sub_cancel_left]
    exact ⟨adj_add k _,l⟩
  have b := a.reflect o (cap (adj_add k _))
  have r : x+d ∈ f.opps (x+p) := by
    rw [b.2,face_mem,Adj,show x+d-(x+p) = d-p by abel]
    exact ⟨s,t⟩
  have g := b.reflect r (cap (adj_add u _))
  rw [neg_neg] at g
  exact ⟨((f.mem_opps.mp (f.opps_symm o)).2).same_other (f.mem_opps.mp r).2,g⟩

end Fold
end FccHP
