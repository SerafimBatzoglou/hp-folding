module

public import CubicHP.Budget
public import Mathlib.Logic.Equiv.Fin.Basic

/-! One occurrence per endpoint and absolute block address, even when
    the two endpoint streams share their physical reference. -/
@[expose] public section
namespace CubicHP
open Code
variable {g n M : ℕ}

def streams (g n : ℕ) : Finset (StreamPacket g n) :=
  ({false,true} : Finset Bool) ×ˢ
    ({none,some Side.AB,some Side.BC} ×ˢ (Finset.univ ×ˢ Finset.univ))

theorem mem_streams (x : StreamPacket g n) : x ∈ streams g n := by
  rcases x with ⟨b,s,e,i⟩
  cases b <;> rcases s with _|(_|_) <;> simp [streams]

theorem streams_card (g n : ℕ) : (streams g n).card = 6*g*n := by
  simp [streams]
  ac_rfl

namespace Graph
variable (G : Graph g)

def degreeBound (Δ : ℕ) := Limited (streams g 1) G.vertexAt Δ

def tag (x : StreamPacket g n) := (G.vertexAt x,x.2.2.2)

def rootPacket (x : StreamPacket g n) : StreamPacket g 1 :=
  (x.1,x.2.1,x.2.2.1,0)

theorem tag_limit {Δ : ℕ} (h : G.degreeBound Δ) :
    Limited (streams g n) G.tag Δ := by
  intro v
  refine (Finset.card_le_card_of_injOn rootPacket ?_ ?_).trans (h v.1)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨mem_streams _,congrArg Prod.fst (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨a,b,c,i⟩ hx ⟨d,e,f,j⟩ hy eq
    have same := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have ij : i = j := congrArg Prod.snd same
    simp only [rootPacket,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rw [ij]

def locate (i : Fin n → Fin M) (x : StreamPacket g n) : StrandPacket g M :=
  (x.2.1,x.2.2.1,i x.2.2.2)

theorem reference_limit {w : ℕ} (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) {i : Fin n → Fin M} (inj : Function.Injective i) :
    Limited (streams g n) (G.site name pos f ∘ locate i) 2 := by
  intro y
  refine (Finset.card_le_card_of_injOn Prod.fst (t := {false,true}) ?_ ?_).trans (by decide)
  · intro x _
    cases x.1 <;> simp
  · rintro ⟨a,b,c,d⟩ hx ⟨e,r,s,t⟩ hy eq
    have same := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have uv := G.site_inj name pos f same
    simp only [locate,Prod.mk.injEq] at uv
    exact Prod.ext eq (Prod.ext uv.1 (Prod.ext uv.2.1 (inj uv.2.2)))

end Graph
end CubicHP
