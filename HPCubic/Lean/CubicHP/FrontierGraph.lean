module

public import CubicHP.FrontierMove

/-! Four readings of two compressed streams. The certificate may
replace the nonsingleton flag by true at any point, provided it
retains the outgoing direct bit and pays the higher next charge. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier

abbrev Pair := Fin 6 × Fin 6

def own (x : ℕ) : Stream := if x < 2 then [] else [if x < 4 then 0 else 9]

def cross (d x : ℕ) :=
  if d%2 = 0 then [2,6,3,7,13,17][x]?.getD 0 else [4,1,5,8,15,18][x]?.getD 0

def flip (x : ℕ) := [0,1,2,3,6,7,4,5,8,9,10,11,12,13,16,17,14,15,18][x]?.getD 0

def next (z : Pair) := z.2.val%2 + if z.2.val < 2 then 0 else 2

def cost (d : ℕ) (z : Pair) :=
  if z.2.val < 2 then 3 else if z.1.val < 2 ∨ z.2.val < 4 ∨ d < 2 then 6 else 8

def charge (d : ℕ) : List Pair → ℕ
  | [] => 0
  | z::zs => cost d z + charge (next z) zs

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

def chunk (d : ℕ) (z : Pair) : Quad Stream :=
  let l := own z.1.val ++ [cross z.1.val z.2.val]
  let r := cross d z.1.val :: own z.2.val
  ⟨l,l.map flip,r,r.map flip⟩

def cat (x y : Quad Stream) : Quad Stream :=
  ⟨x.a++y.a,x.b++y.b,x.c++y.c,x.d++y.d⟩

def streams (d : ℕ) : List Pair → Quad Stream
  | [] => ⟨[],[],[],[]⟩
  | z::zs => cat (chunk d z) (streams (next z) zs)

def Covers (e d : ℕ) := e%2 = d%2 ∧ (2 ≤ d → 2 ≤ e)

theorem Covers.more {d e : ℕ} (p : Covers e d) (z : Pair) : cost d z ≤ cost e z := by
  have := p.2
  unfold cost; split_ifs <;> omega

theorem Covers.same {d e : ℕ} (p : Covers e d) (z : Pair) : chunk d z = chunk e z := by
  simp [chunk,cross,p.1]

structure Config where
  book : Quad Menu
  factor : ℕ
  left : ℕ
  right : ℕ

structure Node where
  flag : ℕ
  debt : ℕ
  waiting : Quad Menu

def blank : Quad Menu := ⟨[],[],[],[]⟩

def points (v : Quad ℕ) : Quad ℤ := ⟨v.a,v.b,v.c,v.d⟩

def Uses (g p : Quad Menu) (w : Quad Stream) (v : Quad ℕ) :=
  Use g.a p.a w.a v.a ∧ Use g.b p.b w.b v.b ∧ Use g.c p.c w.c v.c ∧ Use g.d p.d w.d v.d

def Earned (g : Quad Menu) (w : Quad Stream) (v : Quad ℕ) :=
  Earn g.a w.a v.a ∧ Earn g.b w.b v.b ∧ Earn g.c w.c v.c ∧ Earn g.d w.d v.d

def Moves (g p : Quad Menu) (u : Quad Stream) (q : Quad Menu) (c : Quad ℤ) :=
  Move g.a p.a u.a q.a c.a ∧ Move g.b p.b u.b q.b c.b ∧
  Move g.c p.c u.c q.c c.c ∧ Move g.d p.d u.d q.d c.d

namespace Config

def value (g : Config) (v : Quad ℤ) : ℤ :=
  g.left*(v.a+v.b) + g.right*(v.c+v.d)

def Edge (g : Config) (s : Node) (z : Pair) (t : Node) : Prop :=
  Covers t.flag (next z) ∧ ∃ c, Moves g.book s.waiting (chunk s.flag z) t.waiting c ∧
    (s.debt:ℤ) + g.factor*cost s.flag z ≤ t.debt + g.value c

def Bound (g : Config) (d : ℕ) (zs : List Pair) :=
  ∃ v, Earned g.book (streams d zs) v ∧
    (g.factor:ℤ)*charge d zs ≤ 12*g.factor + g.value (points v)

end Config

variable {g : Config} {s t : Node} {d : ℕ} {z : Pair} {v : Quad ℕ}
  {p q : Quad Menu} {u w : Quad Stream} {c : Quad ℤ}

theorem Moves.apply (h : Moves g.book p u q c) (r : Uses g.book q w v) :
    ∃ y, Uses g.book p (cat u w) y ∧
      g.value (points v) + g.value c ≤ g.value (points y) := by
  obtain ⟨a,b,i,j⟩ := h
  obtain ⟨e,f,k,l⟩ := r
  obtain ⟨x₁,h₁,t₁⟩ := a e
  obtain ⟨x₂,h₂,t₂⟩ := b f
  obtain ⟨x₃,h₃,t₃⟩ := i k
  obtain ⟨x₄,h₄,t₄⟩ := j l
  refine ⟨⟨x₁,x₂,x₃,x₄⟩,⟨h₁,h₂,h₃,h₄⟩,?_⟩
  have a₁ := mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (Int.natCast_nonneg g.left)
  have a₂ := mul_le_mul_of_nonneg_left (add_le_add t₃ t₄) (Int.natCast_nonneg g.right)
  simp only [Config.value,points]
  linarith only [a₁,a₂]

structure Closed (g : Config) (pool : Node → Prop) : Prop where
  root : ∀ d, ∃ s, pool s ∧ Covers s.flag d ∧ s.waiting = blank
  cap : ∀ s, pool s → s.debt ≤ 12*g.factor
  step : ∀ s, pool s → ∀ z, ∃ t, pool t ∧ g.Edge s z t

namespace Closed
variable {pool : Node → Prop} (h : Closed g pool)
include h

theorem segment (zs : List Pair) (p : pool s) (r : Covers s.flag d) :
    ∃ v, Uses g.book s.waiting (streams d zs) v ∧
      (s.debt:ℤ) + g.factor*charge d zs ≤ 12*g.factor + g.value (points v) := by
  induction zs generalizing s d with
  | nil =>
    refine ⟨⟨0,0,0,0⟩,⟨.fresh .nil,.fresh .nil,.fresh .nil,.fresh .nil⟩,?_⟩
    simp [charge,Config.value,points]
    exact_mod_cast h.cap s p
  | cons z zs ih =>
    obtain ⟨t,b,l,c,m,e⟩ := h.step s p z
    obtain ⟨v,a,y⟩ := ih b l
    obtain ⟨x,f,u⟩ := Moves.apply (g := g) m a
    refine ⟨x,by rw [streams,r.same z]; exact f,?_⟩
    have q := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (r.more z)) (Int.natCast_nonneg g.factor)
    rw [charge,Nat.cast_add,mul_add]
    omega

theorem bound (d : ℕ) (zs : List Pair) : g.Bound d zs := by
  obtain ⟨s,p,c,u⟩ := h.root d
  obtain ⟨v,b,r⟩ := h.segment zs p c
  rw [u] at b
  exact ⟨v,⟨b.1.start,b.2.1.start,b.2.2.1.start,b.2.2.2.start⟩,by omega⟩

end Closed
end CubicHP.Ratio.Frontier
