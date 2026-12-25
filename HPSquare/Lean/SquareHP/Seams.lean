module

public import SquareHP.Room

/-! An undirected boundary edge is specified by the direction of its
    supporting line and its lower or left endpoint. Count distinct edges. -/
@[expose] public section
namespace SquareHP
open Flux

abbrev Seam := Bool × Site

def seam (x y : Site) : Seam := (decide (x.2 ≠ y.2),(min x.1 y.1,min x.2 y.2))

theorem seam_swap (x y : Site) : seam y x = seam x y := by
  simp only [seam,ne_comm (a := y.2) (b := x.2),min_comm y.1 x.1,min_comm y.2 x.2]

theorem no_toll {a b x y : Site} (ne : seam a b ≠ seam x y) : toll a b x y = 0 := by
  have u : ¬(a = x ∧ b = y) := by rintro ⟨rfl,rfl⟩; exact ne rfl
  have v : ¬(b = x ∧ a = y) := by rintro ⟨rfl,rfl⟩; exact ne (seam_swap _ _)
  simp [toll,u,v]

def seams (v : ℕ → Site) (l h : ℕ) :=
  (Finset.Ico l h).image fun i => seam (v i) (v (i+1))

theorem seam_count (v : ℕ → Site) (l h : ℕ) :
    (seams v l h).card ≤ h-l := by
  rw [← Nat.card_Ico]
  exact Finset.card_image_le

namespace Seam

/-- Every predicate which is constant across a set of edges. -/
def Stable (E : Finset Seam) (c : Site → Prop) :=
  ∀ x y, Adj x y → seam x y ∈ E → (c x ↔ c y)

theorem Stable.sub {E F : Finset Seam} {c : Site → Prop} (h : Stable F c) (u : E ⊆ F) :
    Stable E c := fun x y a m => h x y a (u m)

theorem Stable.chain {v : ℕ → Site} {l h : ℕ} {c : Site → Prop}
    (s : Stable (seams v l h) c) (u : ∀ i, l ≤ i → i < h → Adj (v i) (v (i+1)))
    (x : Site) (hx : x ∈ (Finset.Icc l h).image v) : c x ↔ c (v l) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
  clear hi hx
  induction i, a using Nat.le_induction with
  | base => rfl
  | succ i li ih =>
    have m := Finset.mem_Ico.mpr (show l ≤ i ∧ i < h from ⟨li,b⟩)
    exact (s _ _ (u i li b) (Finset.mem_image.mpr ⟨i,m,rfl⟩)).symm.trans (ih (by omega))

end Seam

namespace Fold
variable {w : Word} (f : Fold w) (i j : HPos w)

def alongEdges :=
  seams f.atTime (min i.val.val j.val.val) (max i.val.val j.val.val)

theorem along_count : (f.alongEdges i j).card ≤ spacing i j :=
  seam_count _ _ _

theorem along_flow {x y : Site} (u : seam x y ∉ f.alongEdges i j) :
    f.flow i.val.val x y = f.flow j.val.val x y := by
  have aux (a b : ℕ) (le : a ≤ b) (miss : seam x y ∉ seams f.atTime a b) :
      f.flow a x y = f.flow b x y := by
    have eq := Finset.sum_range_add_sum_Ico
      (fun n => toll (f.atTime n) (f.atTime (n+1)) x y) le
    have zero (n) (hn : n ∈ Finset.Ico a b) :
        toll (f.atTime n) (f.atTime (n+1)) x y = 0 :=
      no_toll fun e => miss (Finset.mem_image.mpr ⟨n,hn,e⟩)
    rw [Finset.sum_eq_zero zero,add_zero] at eq
    exact eq
  unfold alongEdges at u
  rcases le_total i.val.val j.val.val with a|a
  · rw [min_eq_left a,max_eq_right a] at u
    exact aux _ _ a u
  · rw [min_eq_right a,max_eq_left a] at u
    exact (aux _ _ a u).symm

theorem along_stable {c : Site → Prop} (s : Seam.Stable (f.alongEdges i j) c) :
    (c (f.pos i.val) ↔ c (f.pos j.val)) ∧ ∀ x ∈ f.arc i j, c x ↔ c (f.pos i.val) := by
  have u := s.chain (fun t _ b => f.step_time (by omega : t+1 < w.length))
  have p : f.pos i.val ∈ f.arc i j := Finset.mem_image.mpr
    ⟨i.val.val,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,f.at_index _⟩
  have q : f.pos j.val ∈ f.arc i j := Finset.mem_image.mpr
    ⟨j.val.val,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,f.at_index _⟩
  exact ⟨(u _ p).trans (u _ q).symm,fun _ a => (u _ a).trans (u _ p).symm⟩

def railEdges (p : ℕ → HPos w) (l h : ℕ) := seams (fun r => f.pos (p r).val) l h

variable {p : ℕ → HPos w} {l h : ℕ}

theorem rail_stable (a : f.linked p l h) {c : Site → Prop}
    (s : Seam.Stable (f.railEdges p l h) c) :
    ∀ x ∈ f.rail p l h, c x ↔ c (f.pos (p l).val) :=
  s.chain (fun r b d =>
    (f.mem_mates.mp (show (p (r+1)).val ∈ f.mates (p r).val from a r b d)).2.2)

theorem rail_flow (le : l ≤ h) (a : f.linked p l h) {x y : Site} (test : Adj x y)
    (out : seam x y ∉ f.railEdges p l h) :
    jump (f.strip p l h) x y = f.flow (p h).val.val x y - f.flow (p l).val.val x y := by
  have aux (r) (m : r ∈ Finset.Ico l h) :
      jump (f.winding (p r).val (p (r+1)).val) x y =
        f.flow (p (r+1)).val.val x y - f.flow (p r).val.val x y := by
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp m
    rw [f.winding_jump (a r u v) test,add_eq_left]
    apply no_toll
    rw [seam_swap (f.pos (p r).val)]
    exact fun e => out (Finset.mem_image.mpr ⟨r,m,e⟩)
  unfold jump at aux
  unfold jump strip
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl aux]
  exact Finset.sum_Ico_sub (fun r => f.flow (p r).val.val x y) le

end Fold
end SquareHP
