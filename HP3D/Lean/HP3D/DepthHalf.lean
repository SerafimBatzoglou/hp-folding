module

public import HP3D.DepthClose

/-! Install the adapters on either side of each selected variable-depth row, then use the general half assembly. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Sweep Parse
noncomputable section

variable {n k W w s P B : ℕ} {p : ℕ → ℝ} {δ : ℝ}
  {F : Fin n → Row k} {f : Bool} {b : Gaps}

theorem Room.oriented {r : Row k} {x z : ℤ} (h : Room w x r)
    {l u : Gaps} (d : k ≤ 20) (a : l.length=20) (b : u.length=20)
    {D : Finset Site} (m : r.sites x z ⊆ D) (e : Bool) :
    Pads.Chain (l++orient e r.word++u) (lane w z) (port w x z r.len e)
      (port w x z r.len (!e)) (6+r.turns+6) (r.sites x z) D r.paid := by
  cases e
  · exact h.chain d a.ge b.ge m
  simpa [orient] using (h.chain (a:=u.reverse) (b:=l.reverse) d
    (by simp [b]) (by simp [a]) m).reverse

def runCost (F : Fin n → Row k) := (∑ i, (6+(F i).turns+6+9)) + 4

def pay (F : Fin n → Row k) := ∑ i, (F i).paid

def scheduled (F : Fin n → Row k) (f : Bool) (i : Fin n) :=
  orient (dir n f i) (F i).word

theorem make (d : k ≤ 20) (y : 2 ≤ n) (sl : w+n+100 ≤ W+P)
    (r : ∀ i, Ready p δ W w s (F i))
    (g : Schedule (scheduled F f) B P b) (a : Fin n → Fin s) :
    Pads.Half n f b (runCost F) ((Prism.place (w+2) f).carry (face F f a)) (pay F) := by
  have lo := (r ⟨0,by omega⟩).shifts
  obtain ⟨l,u,e,t⟩ := g.extend (k:=20) (by omega)
  let x (i : Fin n) : ℤ := 1+(a i).val
  let tip i := port w (x i) (Sweep.level f i.val) (F i).len
  have room (i : Fin n) : Room w (x i) (F i) := by
    have := (r i).fit
    unfold x
    constructor <;> omega
  refine Flight.half (w:=w) (tip:=tip) (A:=line F f a) (m:=fun i => 6+(F i).turns+6)
    (v:=fun i => (F i).paid) ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩ t y
  · intro i j
    exact ⟨((room i).ends _ j).1,((room i).ends _ j).2.1⟩
  · intro i j
    have := ((room i).ends (Sweep.level f i.val) j).2.2
    have := (r i).width
    unfold tip
    omega
  intro i
  exact (room i).oriented d (e i).1 (e i).2
    (subset_biUnion_of_mem (line F f a) (mem_univ i)) _

theorem runCost_le (g : Schedule (scheduled F f) B P b) :
    runCost F ≤ 7*(n*B)+21*n+4 := by
  have h : ∀ i, 6+(F i).turns+6+9 ≤ 7*B+21 := by
    intro i
    obtain ⟨x,y,_,p,t⟩ := g.place i
    rw [scheduled,(Parse.oriented ..).2.2,add_mul,one_mul] at t
    have := (F i).cheap
    omega
  unfold runCost
  refine Nat.add_le_add_right ((sum_le_sum fun i _ => h i).trans ?_) _
  simp
  exact le_of_eq (by ring)

end

end HP3D.Profile.Runs.Depth
