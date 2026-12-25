module

public import SquareFold.MixedList
public import SquareFold.CloseSearch

/-! Normalize nested pairs by one common period shift. The search
only needs two copies of the word and two bits for the
role and partner type. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i s : Bool} {x : ℤ} {p q : Pair} {L : List Pair}

def move (n k : ℤ) (p : Pair) : Pair :=
  ⟨p.direct,p.x-n*k,p.y-n*k,p.single⟩

theorem site_move (h : Hit b i s x) (k : ℤ) : Hit b i s (x-b.n*k) := by
  cases i
  · change b.hit (x-1) ∧ (s = false → b.hit (x+1)) at h
    change b.hit (x-b.n*k-1) ∧ (s = false → b.hit (x-b.n*k+1))
    rw [show x-b.n*k-1=x-1-b.n*k by omega,show x-b.n*k+1=x+1-b.n*k by omega]
    exact ⟨Swing.Near.hit_move h.1 k,fun e => Swing.Near.hit_move (h.2 e) k⟩
  exact Swing.Near.hit_move h k

theorem gap_shift {i s j : Bool} {x y : ℤ} (h : Gap x i s y j) (t : ℤ) :
    Gap (x-t) i s (y-t) j := by
  unfold Gap
  rw [sub_add_eq_add_sub,sub_sub_sub_cancel_right]
  exact ⟨sub_le_sub h.1 le_rfl,h.2⟩

theorem valid_move (h : p.Valid b) (k : ℤ) : (move b.n k p).Valid b := by
  refine ⟨site_move h.l k,site_move h.r k,gap_shift h.gap _,?_⟩
  simp only [move]
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub p.x]
  exact sub_le_sub h.room le_rfl

theorem move_pair (h : p.Before q) (n k : ℤ) : (move n k p).Before (move n k q) := by
  exact ⟨gap_shift h.1 _,gap_shift h.2 _⟩

def alphabet (n : ℤ) : List Pair :=
  let r := List.range (2*n.toNat)
  let bits := [false,true]
  (bits ×ˢ r ×ˢ r ×ˢ bits).map fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩

theorem alphabet_size (n : ℤ) : (alphabet n).length = 4*((2*n.toNat)*(2*n.toNat)) := by
  simp only [alphabet,List.length_map,List.length_product,List.length_range]
  change 2 * (2*n.toNat * (2*n.toNat * 2)) = _
  ring

theorem in_alphabet {n : ℤ} (x : 0 ≤ p.x) (lt : p.x < p.y) (hi : p.y < 2*n) :
    p ∈ alphabet n := by
  refine List.mem_map.mpr ⟨(p.direct,p.x.toNat,p.y.toNat,p.single),?_,?_⟩
  · simp only [List.mem_product,List.mem_range,List.mem_cons,List.not_mem_nil]
    exact ⟨by cases p.direct <;> simp,by omega,by omega,by cases p.single <;> simp⟩
  dsimp only
  rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg (by omega)]

theorem normalized (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Pair.Before) :
    ∃ R : List Pair, R.length = L.length ∧ R.countP Pair.single = L.countP Pair.single ∧
      (∀ m ∈ R, m ∈ alphabet b.n) ∧ (∀ m ∈ R, m.Valid b) ∧ R.Pairwise Pair.Before := by
  cases L with
  | nil => exact ⟨[],rfl,rfl,by simp,good,chain⟩
  | cons m L =>
    let k := m.x / b.n
    have eq : m.x % b.n + b.n*k = m.x := Int.emod_add_mul_ediv _ _
    have lo := Int.emod_nonneg m.x b.pos.ne'
    have hi := Int.emod_lt_of_pos m.x b.pos
    have room := (good m List.mem_cons_self).room
    refine ⟨(m::L).map (move b.n k),List.length_map _,?_,?_,?_,
      List.pairwise_map.mpr (chain.imp fun a => move_pair a _ _)⟩
    · rw [List.countP_map]; rfl
    · intro p j
      obtain ⟨a,i,rfl⟩ := List.mem_map.mp j
      have gap := (good _ i).gap.1
      have sub : m.x ≤ a.x ∧ a.y ≤ m.y := by
        rcases List.mem_cons.mp i with rfl|q
        · exact ⟨le_rfl,le_rfl⟩
        obtain ⟨⟨p,_⟩,⟨s,_⟩⟩ := (List.pairwise_cons.mp chain).1 a q
        split_ifs at * <;> omega
      apply in_alphabet <;> simp only [move] <;> split_ifs at * <;> omega
    intro p j
    obtain ⟨a,i,rfl⟩ := List.mem_map.mp j
    exact valid_move (good _ i) k

instance (x y : ℤ) (i s j : Bool) : Decidable (Gap x i s y j) := by
  unfold Gap; infer_instance

instance (p q : Pair) : Decidable (p.Before q) := by unfold Pair.Before; infer_instance

def checkHit (b : Board w) (i s : Bool) (z : ℤ) : Bool :=
  if i then decide (∃ j ∈ b.sites, (j.val:ℤ) = (z+b.base)%b.n)
  else decide (∃ j ∈ b.sites, (j.val:ℤ) = (z-1+b.base)%b.n) &&
    (s || decide (∃ j ∈ b.sites, (j.val:ℤ) = (z+1+b.base)%b.n))

theorem checkHit_ok : checkHit b i s x = true ↔ Hit b i s x := by
  cases i <;> cases s <;> simp [checkHit,Hit,Sites.Board.hit]

def checkPair (b : Board w) (p : Pair) :=
  checkHit b p.direct p.single p.x && checkHit b (!p.direct) p.single p.y &&
  decide (Gap p.x p.direct p.single p.y (!p.direct) ∧
    p.y + (if p.direct && p.single then 2 else 4) ≤ p.x+b.n)

theorem checkPair_ok : checkPair b p = true ↔ p.Valid b := by
  rw [checkPair,Bool.and_eq_true,Bool.and_eq_true,checkHit_ok,checkHit_ok,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.l,h.r⟩,h.gap,h.room⟩⟩

end SquareFold.Mixed
