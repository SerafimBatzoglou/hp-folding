module

public import SquareFold.SiteSwitch

/-! Pair two nonempty sets of isolated sites in increasing inward
order. It suffices for every cross pair to be legal, even if the
sets have unequal lengths. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing
open Replay (blockCost)

structure Rectangle {w : Word} (b : Board w) (X Y : Finset ℤ) : Prop where
  first : X.Nonempty
  second : Y.Nonempty
  all : ∀ x ∈ X, ∀ y ∈ Y, Back b x y

def Ended {w : Word} (b : Board w) (m : Bool) (X Y : Finset ℤ) (H : ℤ) :=
  ∃ x ∈ X, ∃ y ∈ Y, Crossed b m x y H

variable {w : Word} {b : Board w} {m : Bool} {X Y : Finset ℤ} {H : ℤ}

namespace Rectangle

theorem run (r : Rectangle b X Y)
    (seed : ∀ x ∈ X, ∀ y ∈ Y, Crossed b m x y H) :
    Ended b m X Y (H+2*((min X.card Y.card:ℤ)-1)) := by
  induction X using Finset.strongInductionOn generalizing Y H with
  | _ X ih =>
    obtain ⟨u,i,xmin⟩ := Finset.exists_min_image X id r.first
    obtain ⟨v,j,ymin⟩ := Finset.exists_min_image Y id r.second
    have start := seed u i v j
    have a := Finset.card_pos.mpr r.first
    have d := Finset.card_pos.mpr r.second
    have l := Finset.card_erase_of_mem i
    have k := Finset.card_erase_of_mem j
    by_cases next : 1 < min X.card Y.card
    · have sub : Rectangle b (X.erase u) (Y.erase v) :=
        ⟨Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),
        fun x hx y hy => r.all _ (Finset.mem_erase.mp hx).2 _ (Finset.mem_erase.mp hy).2⟩
      have advance : ∀ x ∈ X.erase u, ∀ y ∈ Y.erase v, Crossed b m x y (H+2) := by
        intro x hx y hy
        obtain ⟨ne,p⟩ := Finset.mem_erase.mp hx
        obtain ⟨nf,q⟩ := Finset.mem_erase.mp hy
        have lo : u ≤ x := xmin _ p
        have hi : v ≤ y := ymin _ q
        have := (r.all u i v j).odd
        have := (r.all x p v j).odd
        have := (r.all u i y q).odd
        apply (r.all x p y q).stay start <;> unfold gap at * <;> constructor <;> omega
      obtain ⟨x,hx,y,hy,z⟩ := ih _ (Finset.erase_ssubset i) sub advance
      exact ⟨x,(Finset.mem_erase.mp hx).2,y,(Finset.mem_erase.mp hy).2,by
        convert z using 1; omega⟩
    exact ⟨u,i,v,j,by convert start using 1; omega⟩

def size (X Y : Finset ℤ) := min X.card Y.card

theorem charge (r : Rectangle b X Y) (m : Bool) :
    blockCost m (size X Y) = blockCost m 1 + 2*((min X.card Y.card:ℤ)-1) := by
  have := Finset.card_pos.mpr r.first
  have := Finset.card_pos.mpr r.second
  have pos : size X Y ≠ 0 := by unfold size; omega
  rw [blockCost,ite_eq_right pos,blockCost,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  unfold size
  simp only [Nat.cast_min,Nat.cast_one]
  omega

theorem beginBlock (r : Rectangle b X Y) (m : Bool) :
    Ended b m X Y (blockCost m (size X Y)) := by
  rw [r.charge]
  exact r.run fun x i y j => (r.all x i y j).openBlock m

theorem after (r : Rectangle b X Y) {s t : Finset ℤ} {k : ℤ} {p : ℤ × ℤ}
    (f : Frame s t b.n b.hit) (i : Belongs s t k p) (h : Done b m s t k p H)
    (a : ∀ x ∈ X, Turn (tx s t b.n k p) x) (c : ∀ y ∈ Y, Turn (ty s t b.n k p) y) :
    Ended b m X Y (H+blockCost m (size X Y)) := by
  rw [r.charge,← add_assoc]
  have v := i.draw f
  exact r.run fun x u y d =>
    (r.all x u y d).switch h v.left.end_hit v.right.end_hit (a x u) (c y d)

end Rectangle

theorem Ended.place (e : Ended b m X Y H) : Nonempty (Placement b.sites m H) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := e
  exact h.place

theorem Ended.resume (e : Ended b m X Y H) {s t : Finset ℤ} {k : ℤ} {q : ℤ × ℤ}
    (a : ∀ x ∈ X, Turn x (lx s t b.n k q)) (c : ∀ y ∈ Y, Turn y (ly s t b.n k q)) :
    Approach b m s t k q H := by
  obtain ⟨x,i,y,j,l,r,p,alt,h⟩ := e
  exact .enter h (by omega) l r ⟨by intro; omega,fun _ => a x i⟩
    ⟨by intro; omega,fun _ => c y j⟩ (by intro; omega)

end SquareFold.Sites
