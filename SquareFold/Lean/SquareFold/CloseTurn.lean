module

public import SquareFold.SwingCircle

/-! A tight turn at the inner end costs at most one contact.
The other end retains its full separation. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP Alignment Alignment.Match SquareFold.Directed
open Sites (Board)
variable {w : Word} {b : Board w} {n : ℤ}

namespace Matchup

structure Close (b : Board w) (m : Matchup) : Prop where
  l : Hit b m.direct m.x
  r : Hit b (!m.direct) m.y
  gap : m.x+2 ≤ m.y ∧ (m.y-m.x)%2 = 0
  room : m.y+4 ≤ m.x+b.n

variable {m p : Matchup}

theorem Close.marks (a : Close b m) : Marks b m.offer := by
  obtain ⟨u,v,_,_⟩ := a
  cases m with
  | mk i x y =>
    cases i <;> constructor <;> simp only [Hit,offer,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false,
      left,right,front,extraL,extraR,lastL,width,add_zero,neg_neg] at u v ⊢
    all_goals first | assumption | (convert u.1 using 1; omega) | (convert u.2 using 1; omega) | (convert v.1 using 1; omega) | (convert v.2 using 1; omega)

theorem Close.shape (a : Close b m) : Shape b.n m.offer := by
  obtain ⟨_,_,⟨d,e⟩,room⟩ := a
  unfold offer
  split <;> constructor <;> first | rfl | (dsimp only; omega)

theorem Close.span_eq (a : Close b m) : span b.n m.offer = m.y-m.x+1 := by
  have g := a.gap.1
  rw [Alignment.span_eq]
  unfold offer
  split <;> simp only [width,Bool.false_eq_true,↓reduceIte] <;> split <;> omega

theorem Close.clear (a : Close b m) : 0 < inner b.n m.offer ∧ 1 < outer b.n m.offer := by
  have g := a.gap.1
  have r := a.room
  rw [inner,outer,a.span_eq]
  have h : width m.offer = 2 := by unfold offer; split <;> rfl
  rw [h]
  omega

theorem step {m p : Matchup}
    (l : m.x + (if p.direct then 2 else 4) ≤ p.x ∧ (p.x-m.x)%2 = 0)
    (r : p.y + (if p.direct then 4 else 2) ≤ m.y ∧ (m.y-p.y)%2 = 0)
    (same : m.direct = p.direct → m.x+4 ≤ p.x ∧ p.y+4 ≤ m.y)
    (c : p.x < p.y) :
    Entry n m.offer p.offer ∧ nested n m.offer p.offer := by
  obtain ⟨l,h⟩ := l
  obtain ⟨r,k⟩ := r
  unfold offer
  cases a : m.direct <;> cases e : p.direct <;>
    simp only [a,e,true_implies,Entry,entryX,entryY,width,left,right,front,switchPrice,startPrice,nested,span,
      Alignment.advance,lap,liftBit,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at l r same ⊢ <;>
    split_ifs <;> omega

end Matchup

def Approach (m p : Matchup) : Prop :=
  (m.x + (if p.direct then 2 else 4) ≤ p.x ∧ (p.x-m.x)%2 = 0) ∧
  (p.y + (if p.direct then 4 else 2) ≤ m.y ∧ (m.y-p.y)%2 = 0) ∧
  (m.direct = p.direct → m.x+4 ≤ p.x ∧ p.y+4 ≤ m.y)

variable {L : List Matchup}

theorem close_pay (good : ∀ m ∈ L, m.Close b) (chain : L.Pairwise Approach) :
    ∃ f : Fold w, 2*(L.length:ℤ) ≤ 1 + paid f b.sites := by
  let R := L.map Matchup.offer
  have data : ∀ m ∈ R, Shape b.n m ∧ SquareFold.Directed.Marks b m ∧
      0 < inner b.n m ∧ 1 < outer b.n m ∧ m.charge = 4 ∧ m.singleton = false := by
    intro m hm
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hm
    have a := good p h
    exact ⟨a.shape,a.marks,a.clear.1,a.clear.2,by unfold Matchup.offer; split <;> rfl,
      by unfold Matchup.offer; split <;> rfl⟩
  have follows : R.Pairwise (fun x y => Entry b.n x y ∧ nested b.n x y) := by
    apply List.pairwise_map.mpr
    exact chain.imp_of_mem fun _ j h =>
      Matchup.step h.1 h.2.1 h.2.2 (by have := (good _ j).gap.1; omega)
  have draw : Drawable b.n R := by
    refine ⟨fun _ i => (data _ i).1,?_,(follows.imp fun h => h.1).isChain,
      (follows.imp fun h => h.2).isChain,fun _ i => (data _ i).2.2.1⟩
    intro m i
    obtain ⟨_,_,_,_,p,s⟩ := data _ i
    simp [startPrice,p,s]
  obtain ⟨f,a⟩ := SquareFold.Directed.pay_list draw (fun _ i => (data _ i).2.1)
  have z : 4*(R.length:ℤ) ≤ bill b.n R + 2 := by
    have all : R.map Match.charge = R.map (fun _ => (4:ℤ)) :=
      List.map_congr_left fun _ h => (data _ h).2.2.2.2.1
    have val : tally R Match.charge = 4*(R.length:ℤ) := by
      rw [tally,all,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm]
    cases e : R with
    | nil => simp [bill]
    | cons x T =>
      rw [e] at data val
      have u := (data x List.mem_cons_self).2.2.2.1
      have v := (data _ (List.getLast_mem (by simp))).2.2.1
      rw [bill,val,Drawing.Opening.loss,Drawing.Opening.loss]
      split_ifs <;> omega
  have len : R.length = L.length := List.length_map _
  exact ⟨f,by omega⟩

end SquareFold.Swing
