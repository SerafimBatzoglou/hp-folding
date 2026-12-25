module

public import SquareFold.LaneRules

/-! A parallel rung transition, including the mask of free exterior rays
and the bonus for either a slide or an odd switch. -/
@[expose] public section
namespace SquareFold.Lane

variable {n x y z w u v : ℕ} {o s c a b d : ℕ → Bool}

def allows (n odd spend clear nearBoth left right : ℕ) :=
  (spend &&& (clear ||| (odd &&& nearBoth))) |||
  ((spend ^^^ ones n) &&& ((odd ^^^ ones n) ||| (left &&& right) ||| nearBoth))

def free (n odd spend clear nearBoth : ℕ) :=
  ((spend ^^^ ones n) &&& (odd ||| clear)) ||| (odd &&& nearBoth)

def bonus (n odd spend left right : ℕ) :=
  (spend &&& (odd ^^^ ones n)) + (spend &&& odd &&& left) + (spend &&& odd &&& right)

theorem allows_ok (p : Flag n x o) (q : Flag n y s) (r : Flag n z c)
    (t : Flag n w a) (l : Flag n u b) (h : Flag n v d) :
    Flag n (allows n x y z w u v)
      (fun i => Single.allows (o i) (s i) (c i) (a i) (b i) (d i)) := by
  have k := (q.band (r.bor (p.band t))).bor (q.neg.band ((p.neg.bor (l.band h)).bor t))
  apply k.view.map
  intro i _
  dsimp only [Single.allows]
  cases s i <;> simp

theorem free_ok (p : Flag n x o) (q : Flag n y s) (r : Flag n z c) (t : Flag n w a) :
    Flag n (free n x y z w) (fun i => Single.free (o i) (s i) (c i) (a i)) :=
  (q.neg.band (p.bor r)).bor (p.band t)

theorem bit_cost (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide

theorem bonus_ok (p : Flag n x o) (q : Flag n y s) (l : Flag n u b) (h : Flag n v d) :
    View n (bonus n x y u v) (fun i => Single.bonus (o i) (s i) (b i) (d i)) := by
  have h₂ (x y : Bool) : x.toNat+y.toNat < B :=
    (Nat.add_le_add (bit_cost _) (bit_cost _)).trans_lt (by decide)
  have h₃ (x y z : Bool) : x.toNat+y.toNat+z.toNat < B :=
    (Nat.add_le_add (Nat.add_le_add (bit_cost _) (bit_cost _)) (bit_cost _)).trans_lt (by decide)
  exact ((q.band p.neg).view.plus ((q.band p).band l).view (fun _ _ => h₂ _ _)).plus
    ((q.band p).band h).view (fun _ _ => h₃ _ _ _)

structure Move (α : Type) where
  ok : α
  fresh : α
  gain : ℕ

namespace Single

def step (c s l a b x y : ℕ) (clear use : Bool) : Move Bool :=
  let active := decide (x ≠ 0)
  let spend := use && active
  let odd := hits c a ^^ hits c x
  let short := near s a x && near s y b
  let dx := far l a x
  let dy := far l y b
  let ok := decide (a < x) && decide (x < y) && decide (y < b) &&
    (hits c x ^^ hits c y) && allows odd spend clear short dx dy
  ⟨!active || ok, free odd spend clear short,
    (active && far l x y).toNat + bonus odd spend dx dy⟩

theorem gain_le (c s l a b x y : ℕ) (clear use : Bool) :
    (step c s l a b x y clear use).gain ≤ 3 :=
  Nat.add_le_add (bit_cost _) (bonus_le _ _ _ _)

theorem idle (c s l a b y : ℕ) (clear use : Bool) :
    (step c s l a b 0 y clear use).gain = 0 := by
  simp [step,bonus]

end Single

def step (n c s l a b x y clear use : ℕ) : Move ℕ :=
  let active := nonzero n x
  let spend := use &&& active
  let odd := hits n c a ^^^ hits n c x
  let short := near n s a x &&& near n s y b
  let dx := far n l a x
  let dy := far n l y b
  let ok := gt n x a &&& gt n y x &&& gt n b y &&&
    (hits n c x ^^^ hits n c y) &&& allows n odd spend clear short dx dy
  ⟨(active ^^^ ones n) ||| ok, free n odd spend clear short,
    (active &&& far n l x y) + bonus n odd spend dx dy⟩

structure Moves (n : ℕ) (q : Move ℕ) (p : ℕ → Move Bool) : Prop where
  ok : Flag n q.ok (fun i => (p i).ok)
  fresh : Flag n q.fresh (fun i => (p i).fresh)
  gain : View n q.gain (fun i => (p i).gain)

theorem step_ok {C S L A D X Y : ℕ → ℕ} {l r t j k : ℕ}
    (hc : View n l C) (hs : View n r S) (hl : View n t L)
    (ha : Narrow n j A) (hb : Narrow n k D) (hx : Narrow n x X) (hy : Narrow n y Y)
    (hf : Flag n u c) (hg : Flag n v d) :
    Moves n (step n l r t j k x y u v)
      (fun i => Single.step (C i) (S i) (L i) (A i) (D i) (X i) (Y i) (c i) (d i)) := by
  have act := hx.active
  have spend := hg.band act
  have odd := (hits_ok hc ha).bxor (hits_ok hc hx)
  have short := (near_ok hs ha hx).band (near_ok hs hy hb)
  have dx := far_ok hl ha hx
  have dy := far_ok hl hy hb
  have opp := (hits_ok hc hx).bxor (hits_ok hc hy)
  refine ⟨act.neg.bor (((((hx.later ha).band (hy.later hx)).band (hb.later hy)).band opp).band
    (allows_ok odd spend hf short dx dy)), free_ok odd spend hf short, ?_⟩
  exact (act.band (far_ok hl hx hy)).view.plus (bonus_ok odd spend dx dy)
    (fun _ _ => (Nat.add_le_add (bit_cost _) (Single.bonus_le _ _ _ _)).trans_lt (by decide))

end SquareFold.Lane
