module

public import HP3D.DepthInterface

/-! Sum the links to the next higher row without double counting. Translation or inversion preserves each face's geometric volume. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {n k s w : ℕ}

def heightAt (f : Bool) (i : Fin n) := Sweep.level f i.val

theorem height_inj (f : Bool) : Function.Injective (heightAt (n:=n) f) :=
  fun _ _ h => Fin.ext (Sweep.level_inj f h)

theorem neighbors (n : ℕ) (f : Bool) :
    ∃ (I : Finset (Fin n)) (next : Fin n → Fin n), I.card=n-1 ∧
      ∀ i ∈ I, heightAt f (next i)=heightAt f i+1 := by
  cases f
  · let I : Finset (Fin n) := univ.filter fun i => 0 < i.val
    refine ⟨I,(fun i => ⟨i.val-1,by omega⟩),?_,?_⟩
    · rw [← Nat.card_Ico 1 n]
      exact card_bij (fun i _ => i.val) (by simp [I,Nat.succ_le_iff])
        (fun _ _ _ _ e => Fin.ext e) (fun j e => by
          obtain ⟨a,b⟩ := mem_Ico.mp e
          exact ⟨⟨j,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩)
    intro i u
    have := (mem_filter.mp u).2
    simp [heightAt,Sweep.level,Prism.sign]
    omega
  let I : Finset (Fin n) := univ.filter fun i => i.val+1<n
  let next (i : Fin n) : Fin n := ⟨min (i.val+1) (n-1),by omega⟩
  refine ⟨I,next,?_,?_⟩
  · rw [← card_range (n-1)]
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
    · intro i h
      have := (mem_filter.mp h).2
      exact mem_range.mpr (by omega)
    intro i h
    have := mem_range.mp h
    exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,rfl⟩
  intro i h
  have := (mem_filter.mp h).2
  simp [heightAt,Sweep.level,Prism.sign,next]
  omega

def rowSum (r : Fin n → Row k) (f : Bool) (a : Fin n → Fin s) :=
  ∑ i, (volume (line r f a i):ℝ)

theorem account (r : Fin n → Row k) (f : Bool) (a : Index n → Fin s)
    {I : Finset (Fin n)} {next : Fin n → Fin n}
    (g : ∀ i ∈ I, heightAt f (next i)=heightAt f i+1) :
    rowSum r f (project a f) +
      2*(∑ i ∈ I, (links (line r f (project a f) i) (line r f (project a f) (next i)):ℝ)) ≤
      (volume (carried w r f a):ℝ) := by
  have h (i : Fin n) : planar (line r f (project a f) i) (heightAt f i) := by
    intro x b
    rw [line,← Row.footprint,Posts.member] at b
    obtain ⟨_,_,_,e⟩ := b
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    rw [pointAt,site_height]
    rfl
  have t := Missing.account _ (height_inj f) h g
  have y : volume (carried w r f a) = volume (face r f (project a f)) :=
    (Prism.place (w+2) f).count _ _
  rw [y,rowSum,face]
  exact_mod_cast t

end

end HP3D.Profile.Runs.Depth
