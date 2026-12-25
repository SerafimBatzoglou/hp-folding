module

public import HP3D.DepthInput

/-! In every slot choose one row with a guaranteed payment for all shifts. Orient it according to the parity of the row and the side of the midpoint. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}

def fee (k M P m : ℕ) (δ : ℝ) : ℝ :=
  4*((k:ℝ)+1)+4*M*δ+4*((P:ℝ)+m)

def Priced {k : ℕ} (B M P m : ℕ) (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ) (r : Row k) :=
  ∀ x z : ℤ, 2*((M:ℝ)*V+B) ≤
    (volume (r.sites x z):ℝ)+2*(r.paid+(positives r.word:ℝ))+
    2*M*(χ*totalEdges k p)+fee k M P m δ

structure Setup (t : Sample) (F : Fin t.n → Row (key j).k) (f : Bool)
    (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ) (B M P W w s : ℕ) (b : Gaps) : Prop where
  slots : Schedule (scheduled F f) B P b
  ready : ∀ i, Ready p δ W w s (F i)
  priced : ∀ i, Priced B M P t.span χ V p δ (F i)

theorem flip {x y u : Gaps} {r : Bool} (h : orient (f ^^ r) u=x++a++y) :
    ∃ l d, orient f u=l++orient r a++d := by
  cases r
  · exact ⟨x,y,by cases f <;> exact h⟩
  exact ⟨y.reverse,x.reverse,by cases f <;> simpa [orient] using congrArg List.reverse h⟩

theorem Input.row (h : Input t j χ V p δ B M P W w s) (g : Sweep.Piece t f B b)
    (i : Fin t.n) :
    ∃ r : Row (key j).k, Ready p δ W w s r ∧ Priced B M P t.span χ V p δ r ∧
      ∃ x y : Gaps, b=x++orient (Sweep.dir t.n f i) r.word++y ∧ i.val*B+P ≤ x.length ∧
        x.length+(orient (Sweep.dir t.n f i) r.word).length+P ≤ (i.val+1)*B := by
  have d := h.layout
  have := h.room
  have := h.budget
  have := g.length
  have m := Nat.mul_le_mul_right B i.isLt
  rw [Nat.succ_mul] at m
  obtain ⟨x,y,k,c,z,e⟩ := g.extract (s:=i.val*B+P) (L:=M) (by omega)
  let rev := Sweep.dir t.n f i
  obtain ⟨u,l,v⟩ := h.active _ c (f ^^ rev)
  obtain ⟨r,t',o⟩ :=
    (h.accurate _ c (f ^^ rev)).select h.key_ok h.small h.rate h.dense u
  obtain ⟨x',y',a⟩ := r.ready.part
  obtain ⟨l',d',a'⟩ := flip a
  have z' := (Parse.oriented f (t.partWord k M)).2.2.trans (t.size_part c)
  rw [a',List.length_append,List.length_append] at z'
  refine ⟨r.row,⟨by omega,h.room,by omega,r.ready.uniform⟩,?_,x++l',d'++y,
    by rw [e,a']; simp [rev],by rw [List.length_append]; omega,
    by rw [List.length_append,add_mul,one_mul]; unfold rev at *; omega⟩
  intro X Z
  have q := r.estimate X Z
  have w' := (Parse.oriented (f ^^ rev) (t.partWord k M)).2.2.trans (t.size_part c)
  rw [w'] at q o
  have a : (B:ℝ) ≤ r.row.word.length+2*((P:ℝ)+t.span) := by
    exact_mod_cast (show B ≤ r.row.word.length+2*(P+t.span) by omega)
  unfold fee
  linarith only [q,a]

theorem Input.setup (h : Input t j χ V p δ B M P W w s) (g : Sweep.Piece t f B b) :
    ∃ F : Fin t.n → Row (key j).k, Setup (j:=j) t F f χ V p δ B M P W w s b := by
  choose F z using h.row g
  exact ⟨F,⟨g.length,fun i => (z i).2.2⟩,fun i => (z i).1,fun i => (z i).2.1⟩

end

end HP3D.Profile.Runs.Depth
