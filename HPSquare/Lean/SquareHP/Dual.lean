module

public import SquareHP.Flux

/-! Dual faces are indexed by their lower left vertices. Differences of
    potentials across an edge measure the oriented flow through that edge. -/

@[expose] public section
namespace SquareHP.Flux

def west (p : Site) : Site := (p.1-1,p.2)
def south (p : Site) : Site := (p.1,p.2-1)

def left (a b : Site) : Site :=
  if a.1 < b.1 then a else if b.1 < a.1 then south b else
    if a.2 < b.2 then west a else b

def jump (F : Site → ℤ) (a b : Site) : ℤ := F (left a b) - F (left b a)

/-- Net traversal of the test edge x to y. -/
def toll (a b x y : Site) : ℤ :=
  (if a = x ∧ b = y then 1 else 0) - (if b = x ∧ a = y then 1 else 0)

/-- Contribution of an endpoint for a horizontal test edge. -/
def charge (x y a : Site) : ℤ :=
  if x.1 < y.1 then ray (south x) a else
    if y.1 < x.1 then -ray (south y) a else 0

theorem jump_symm (F : Site → ℤ) (x y : Site) : jump F y x = -jump F x y := by
  simp [jump]

theorem toll_symm (a b x y : Site) : toll a b y x = -toll a b x y := by
  simp only [toll, and_comm, neg_sub]

theorem charge_symm (x y a : Site) : charge y x a = -charge x y a := by
  unfold charge
  split_ifs <;> omega

theorem jump_north {a b : Site} (h : Adj a b) (x : Site) :
    jump (edge a b) x (north x) = toll a b x (north x) := by
  have u := unit_cases h
  simp [jump, left, north, west, edge, toll, Prod.ext_iff]
  split_ifs <;> omega

theorem jump_east {a b : Site} (h : Adj a b) (x : Site) :
    jump (edge a b) x (east x) =
      toll a b x (east x) + charge x (east x) a - charge x (east x) b := by
  have u := unit_cases h
  have id (p : Site) :
      (if x.2 < p.2 then (1:ℤ) else 0) - (if x.2-1 < p.2 then 1 else 0) =
      -(if p.2 = x.2 then 1 else 0) := by split_ifs <;> omega
  have e :
      jump (edge a b) x (east x) =
        if x.1 < a.1 then
          (if a.2 = x.2 then 1 else 0) - (if b.2 = x.2 then 1 else 0) else 0 := by
    simp [jump, left, east, south, edge]
    have ha := id a
    have hb := id b
    split_ifs <;> omega
  rw [e]
  simp [charge,ray,south,east,toll,Prod.ext_iff]
  split_ifs <;> omega

theorem jump_edge {a b x y : Site} (h : Adj a b) (test : Adj x y) :
    jump (edge a b) x y = toll a b x y + charge x y a - charge x y b := by
  have rev (p q : Site)
      (e : jump (edge a b) p q = toll a b p q + charge p q a - charge p q b) :
      jump (edge a b) q p = toll a b q p + charge q p a - charge q p b := by
    rw [jump_symm,e,toll_symm,charge_symm q p a,charge_symm q p b]
    omega
  have n (p : Site) :
      jump (edge a b) p (north p) =
        toll a b p (north p) + charge p (north p) a - charge p (north p) b := by
    rw [jump_north h]
    simp [charge,north]
  rcases unit_cases test with e|e|e|e
  · rw [show y = east x from Prod.ext e.1 e.2]
    exact jump_east h x
  · rw [show x = east y by ext <;> simp only [east] <;> omega]
    exact rev _ _ (jump_east h y)
  · rw [show y = north x from Prod.ext e.1 e.2]
    exact n x
  · rw [show x = north y by ext <;> simp only [north] <;> omega]
    exact rev _ _ (n y)

end SquareHP.Flux
