module

public import CubicHP.FrontierBits

/-! Certificates for a fixed input block. Slot 0 reports the credit
after its initial part. Slot 1 is the completion after the entire
block. Higher slots record partial matches. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

abbrev Bag := List (ℕ × ℕ)
abbrev Key := ℕ → Stream

def tail (d : Key) (i : ℕ) := if i < 2 then [] else d i
def unpack (d : Key) (p : Bag) : Menu := p.map fun e => (tail d e.1,e.2)
def proper (p : Bag) := p.all fun e => e.1 < 192 && e.2 < 128

def wants : Bag → ℕ
  | [] => 0
  | (i,v)::p => ask i v ||| wants p

def byte (k i : ℕ) := (k >>> (8*i)) &&& 255

def supply (k : ℕ) : Bag → ℕ
  | [] => 0
  | (i,v)::p =>
    let j := byte k i
    if j = 0 then supply k p else fill (j-1) v ||| supply k p

/-- Check a pattern against the block, leaving exactly the requested masks. -/
def fits : Stream → Stream → Stream → Bool
  | m, [], r => m == r
  | [], _::_, _ => false
  | a::m, x::u, r => a.testBit x && fits m u r

def stage (u v : Stream) (j : ℕ) := if j = 0 then u else u++v

def matchesAt (d : Key) (u v : Stream) (k i : ℕ) :=
  let j := byte k i
  j = 0 || fits (tail d i) (stage u v (j-1)) (tail d (j-1))

def good (d : Key) (u v : Stream) (k : ℕ) :=
  (List.range 192).all (matchesAt d u v k)

def Grant (g p : Menu) (u m : Stream) (h : ℕ) :=
  ∀ w r t, Reads m w r → Earn g r t → ∃ s, Use g p (u++w) s ∧ h+t ≤ s

variable {d : Key} {p q : Bag} {g b : Menu} {m u v w r : Stream} {i j k s h t : ℕ}

theorem fits_reads (a : fits m u v) (l : Reads v w r) : Reads m (u++w) r := by
  induction u generalizing m with
  | nil =>
    have : m = v := by simpa [fits] using a
    exact this.symm ▸ l
  | cons x xs ih =>
    cases m with
    | nil => simp [fits] at a
    | cons y ys =>
      simp only [fits,Bool.and_eq_true] at a
      exact ⟨a.1,ih a.2⟩

theorem wanted (e : (i,h) ∈ p) : hit (wants p) i h := by
  induction p with
  | nil => simp at e
  | cons y p ih =>
    obtain ⟨j,v⟩ := y
    rcases List.mem_cons.mp e with e|e
    · cases e
      exact hit_or.mpr (.inl (hit_ask ..))
    exact hit_or.mpr (.inr (ih e))

theorem supplied (a : proper p) (b : h < 256) (e : hit (supply k p) i h) :
    ∃ j v, (j,v) ∈ p ∧ byte k j = i+1 ∧ h ≤ v := by
  induction p with
  | nil => simp [hit,supply] at e
  | cons x p ih =>
    obtain ⟨j,v⟩ := x
    simp only [proper,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at a
    have go (l : hit (supply k p) i h) :
        ∃ y t, (y,t) ∈ (j,v)::p ∧ byte k y = i+1 ∧ h ≤ t := by
      obtain ⟨y,t,u,r⟩ := ih a.2 l
      exact ⟨y,t,List.mem_cons_of_mem _ u,r⟩
    rw [supply] at e
    split at e
    · exact go e
    rcases hit_or.mp e with l|l
    · have := hit_fill b (by have := a.1.2; omega : v < 256) l
      exact ⟨j,v,List.mem_cons_self ..,by omega,this.2⟩
    exact go l

theorem proper_entry (a : proper p) (e : (i,h) ∈ p) : i < 192 ∧ h < 128 := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp a (i,h) e

theorem rule_mem (d : Key) (a : (i,h) ∈ p) : (tail d i,h) ∈ unpack d p :=
  List.mem_map.mpr ⟨_,a,rfl⟩

theorem grant_supply (x : good d u v k) (a : proper p) (pool : unpack d p ⊆ b++g)
    (l : h < 256) (e : hit (supply k p) i h) :
    h < 128 ∧ Grant g b (stage u v i) (tail d i) h := by
  obtain ⟨j,y,m,z,f⟩ := supplied a l e
  obtain ⟨c,w⟩ := proper_entry a m
  have r := List.all_eq_true.mp x j (List.mem_range.mpr c)
  simp [matchesAt,z] at r
  refine ⟨by omega,?_⟩
  intro s t n g₁ g₂
  exact ⟨_,Use.both (pool (rule_mem d m)) (fits_reads r g₁) g₂,by simp; omega⟩

theorem skip (u : Stream) : Earn g w s → Earn g (u++w) s := by
  intro a
  induction u with
  | nil => exact a
  | cons x _ ih => exact .skip x ih

theorem zero (g b : Menu) (u m : Stream) : Grant g b u m 0 := by
  intro w r t l a
  exact ⟨_,.fresh (skip u (a.ignore l)),by simp⟩

theorem Grant.join (a : Grant g b u [] h) (p : Grant g [] v m t) :
    Grant g b (u++v) m (h+t) := by
  intro w r j l e
  obtain ⟨s,f,y⟩ := p _ _ _ l e
  obtain ⟨q,z,x⟩ := a _ _ _ (show Reads [] (v++w) (v++w) from rfl) f.start
  exact ⟨q,by rwa [List.append_assoc],by omega⟩

end CubicHP.Ratio.Frontier.Packed
