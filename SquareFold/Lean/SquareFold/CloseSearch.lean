module

public import SquareFold.CloseRing

/-! Search for a fixed number of matches using representatives in
two copies of the period. Every longer chain has the required prefix. -/
@[expose] public section
namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {x : ℤ} {m p : Matchup} {L : List Matchup}

def move (n k : ℤ) (m : Matchup) : Matchup :=
  ⟨m.direct,m.x-n*k,m.y-n*k⟩

theorem hit_move (h : b.hit x) (k : ℤ) : b.hit (x-b.n*k) := by
  unfold Sites.Board.hit
  rw [show x-b.n*k+b.base = x+b.base-b.n*k by omega,Int.sub_mul_emod_self_left]
  exact h

theorem site_move (h : Hit b i x) (k : ℤ) : Hit b i (x-b.n*k) := by
  cases i
  · change b.hit (x-1) ∧ b.hit (x+1) at h
    change b.hit (x-b.n*k-1) ∧ b.hit (x-b.n*k+1)
    rw [show x-b.n*k-1=x-1-b.n*k by omega,show x-b.n*k+1=x+1-b.n*k by omega]
    exact ⟨hit_move h.1 k,hit_move h.2 k⟩
  exact hit_move h k

theorem close_move (h : m.Close b) (k : ℤ) : (move b.n k m).Close b := by
  obtain ⟨u,v,⟨_,_⟩,_⟩ := h
  refine ⟨site_move u k,site_move v k,?_,?_⟩ <;> simp only [move] <;> omega

theorem move_pair (h : Approach m p) (n k : ℤ) : Approach (move n k m) (move n k p) := by
  rcases p with ⟨i,x,y⟩
  cases i <;> simp only [move,Approach,Bool.false_eq_true,↓reduceIte] at h ⊢
  all_goals
    obtain ⟨⟨_,_⟩,⟨_,_⟩,g⟩ := h
    refine ⟨by omega,by omega,fun e => ?_⟩
    have := g e
    omega

def alphabet (n : ℤ) : List Matchup :=
  let r := List.range (2*n.toNat)
  ([false,true] ×ˢ r ×ˢ r).map fun t => ⟨t.1,t.2.1,t.2.2⟩

theorem alphabet_size (n : ℤ) : (alphabet n).length = 2*((2*n.toNat)*(2*n.toNat)) := by
  simp only [alphabet,List.length_map,List.length_product,List.length_range]
  rfl

theorem in_alphabet {n : ℤ} (x : 0 ≤ m.x) (lt : m.x < m.y) (hi : m.y < 2*n) :
    m ∈ alphabet n := by
  refine List.mem_map.mpr ⟨(m.direct,m.x.toNat,m.y.toNat),?_,?_⟩
  · simp only [List.mem_product,List.mem_range,List.mem_cons,List.not_mem_nil]
    refine ⟨by cases m.direct <;> simp,by omega,by omega⟩
  dsimp only
  rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg (by omega)]

def chains (n : ℤ) : ℕ → List (List Matchup)
  | 0 => [[]]
  | r+1 => (alphabet n ×ˢ chains n r).map fun z => z.1 :: z.2

theorem chain_count (n : ℤ) (r : ℕ) :
    (chains n r).length = (2*((2*n.toNat)*(2*n.toNat)))^r := by
  induction r with
  | zero => simp [chains]
  | succ r ih => rw [chains,List.length_map,List.length_product,alphabet_size,ih,pow_succ']

theorem mem_chains (n : ℤ) (r : ℕ) :
    L ∈ chains n r ↔ L.length = r ∧ ∀ m ∈ L, m ∈ alphabet n := by
  induction r generalizing L with
  | zero => cases L <;> simp [chains]
  | succ r ih =>
    cases L with
    | nil => simp [chains]
    | cons a L =>
      simp only [chains,List.mem_map,Prod.exists,List.mem_product,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      constructor
      · rintro ⟨_,_,⟨h,k⟩,rfl,rfl⟩
        exact ⟨(ih.mp k).1,h,(ih.mp k).2⟩
      rintro ⟨e,i,j⟩
      exact ⟨_,_,⟨i,ih.mpr ⟨e,j⟩⟩,rfl,rfl⟩

theorem normalized {r : ℕ} (h : ChainSize b r) :
    ∃ L ∈ chains b.n r, (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach := by
  obtain ⟨L,u,v,rfl⟩ := h
  cases L with
  | nil => exact ⟨[],by simp [chains],u,v⟩
  | cons m L =>
    let k := m.x / b.n
    have eq : m.x % b.n + b.n*k = m.x := Int.emod_add_mul_ediv _ _
    have lo := Int.emod_nonneg m.x b.pos.ne'
    have hi := Int.emod_lt_of_pos m.x b.pos
    have room := (u m List.mem_cons_self).room
    refine ⟨(m::L).map (move b.n k),(mem_chains _ _).mpr ⟨List.length_map _,?_⟩,?_,
      List.pairwise_map.mpr (v.imp fun a => move_pair a _ _)⟩
    · intro p j
      obtain ⟨a,i,rfl⟩ := List.mem_map.mp j
      have gap := (u _ i).gap.1
      have sub : m.x ≤ a.x ∧ a.y ≤ m.y := by
        rcases List.mem_cons.mp i with rfl|q
        · exact ⟨le_rfl,le_rfl⟩
        obtain ⟨⟨p,_⟩,⟨s,_⟩,_⟩ := (List.pairwise_cons.mp v).1 a q
        split_ifs at * <;> omega
      apply in_alphabet <;> simp only [move] <;> omega
    intro p j
    obtain ⟨a,i,rfl⟩ := List.mem_map.mp j
    exact close_move (u _ i) k

def checkHit (b : Board w) (i : Bool) (z : ℤ) : Bool :=
  if i then decide (∃ j ∈ b.sites, (j.val:ℤ) = (z+b.base)%b.n)
  else decide (∃ j ∈ b.sites, (j.val:ℤ) = (z-1+b.base)%b.n) &&
    decide (∃ j ∈ b.sites, (j.val:ℤ) = (z+1+b.base)%b.n)

theorem checkHit_ok : checkHit b i x = true ↔ Hit b i x := by
  cases i <;> simp [checkHit,Hit,Sites.Board.hit]

def checkPair (b : Board w) (m : Matchup) :=
  checkHit b m.direct m.x && checkHit b (!m.direct) m.y &&
  decide ((m.x+2 ≤ m.y ∧ (m.y-m.x)%2 = 0) ∧ m.y+4 ≤ m.x+b.n)

theorem checkPair_ok : checkPair b m = true ↔ m.Close b := by
  simp only [checkPair,Bool.and_eq_true,checkHit_ok,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.l,h.r⟩,h.gap,h.room⟩⟩

instance (m p : Matchup) : Decidable (Approach m p) := by
  unfold Approach
  infer_instance

def accepts (b : Board w) (L : List Matchup) :=
  L.all (checkPair b) && decide (L.Pairwise Approach)

theorem accepts_ok : accepts b L = true ↔ (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,checkPair_ok,decide_eq_true_eq]

def pick (b : Board w) (r : ℕ) := (chains b.n r).find? (accepts b)

theorem pick_none {r : ℕ} : pick b (r+1) = none ↔ Low b r := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro no large
    obtain ⟨L,i,g⟩ := normalized large
    exact no _ i (accepts_ok.mpr g)
  intro low L i good
  obtain ⟨a,c⟩ := accepts_ok.mp good
  exact low ⟨L,a,c,((mem_chains _ _).mp i).1⟩

theorem pick_some {r : ℕ} (e : pick b r = some L) :
    L.length = r ∧ (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach ∧
    ∃ f : Fold w, 2*(r:ℤ) ≤ 1 + paid f b.sites := by
  obtain ⟨a,c⟩ := accepts_ok.mp (List.find?_some e)
  have h := ((mem_chains _ _).mp (List.mem_of_find?_eq_some e)).1
  exact ⟨h,a,c,(show ChainSize b r from ⟨L,a,c,h⟩).paid_bound⟩


end SquareFold.Swing.Near
