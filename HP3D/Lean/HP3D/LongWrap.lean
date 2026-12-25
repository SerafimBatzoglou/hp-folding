module

public import HP3D.LongPrize

/-! Attach independently paid ascents around a path whose payment is strictly internal. Shift an isolated tube to any starting level and row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

variable {τ : ℕ → Prop} {D : Finset Site} {s t r : Set Cell} {x y z w : Cell}
  {n a b m k l j u v e : ℕ}

theorem wrap (left : Prize τ D s x y a k u)
    (mid : Prize (Within (fun i => τ (a+i)) m) D t y z m l v)
    (right : Prize (fun i => τ (n-i)) D r w z b j e)
    (len : n=a+m+b) (pos : 0 < m)
    (fst : ∀ d ∈ s, d ∈ t → d=y) (snd : ∀ d ∈ s∪t, d ∈ r → d=z) :
    Prize τ D (s∪t∪r) x w n (k+l+j) (u+v+e) := by
  have h := left.add (ρ:=fun i => i<a+m ∧ τ i) mid fst
    (.inr (fun h => Nat.lt_irrefl _ h.1)) (fun _ i h => ⟨by omega,h⟩)
    (fun _ _ h => ⟨Nat.add_lt_add_left h.2.1 _,h.2.2⟩)
  have g := right.flip (σ:=fun i => τ (a+m+i)) (by
    intro i hi d
    rwa [← show n-i=a+m+(b-i) by omega])
  rw [len]
  exact h.add g snd (.inl (fun l => Nat.lt_irrefl _ l.1)) (fun _ _ y => y.2) (fun _ _ => id)

theorem move (h : Painted τ s x y n k u) (d : Cell) (sub : ∀ p ∈ s, d+p ∈ t) :
    Painted τ t (d+x) (d+y) n k u := by
  obtain ⟨B,o,f,g,p,c,l⟩ := h
  refine ⟨shift (site d) B,fun i => d+o i,
    ⟨congrArg (d+·) f.start,congrArg (d+·) f.finish,fun _ a => sub _ (f.inside _ a),?_⟩,
    fun _ a _ b e => g _ a _ b (add_left_cancel e),?_,by rwa [volume_shift],?_⟩
  · intro i e
    simpa only [add_comm d] using (f.step i e).shift d
  · simpa only [steps,site_add,add_sub_add_left_eq_sub] using p
  intro z hz
  obtain ⟨q,eq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨i,a,b,rfl⟩ := l q eq
  exact ⟨i,a,b,site_add ..⟩

def tunnel (y z : ℤ) : Set Cell := {p |
  (p 0=0 ∨ p 0=1) ∧ y < p 1 ∧ z-2 ≤ p 2 ∧ p 2 ≤ z}

def entry (x y z : ℤ) (f : Bool) := pt x (y+1) (z+railZ f)

theorem install {o : ℕ → ℕ} (h : Roster τ n k o) (a : 2 ≤ k) (y z : ℤ) (f : Bool) :
    Painted (fun i => τ (1+i)) (tunnel y z) (entry 0 y z f) (entry 1 y z f)
      (n-2) (12+10*((k-3)/2)) ((k-3)/2) := by
  have d := h.space a
  have w := isolated (x:=0) (x':=1) (.inl rfl) f h.inner (by omega)
  have p := move (t:=tunnel y z) w (pt 0 y z) (by
    rintro c ⟨i,g,l,t⟩
    simp only [tunnel,Set.mem_ofPred_eq,Pi.add_apply]
    simp
    omega)
  have s (i : ℤ) : pt 0 y z + Tube.base i 1 f = entry i y z f := by
    unfold entry; apply Face.coords <;> simp [Tube.base]
  rwa [s,s] at p

end Long

end HP3D.Profile.Runs.Returns
