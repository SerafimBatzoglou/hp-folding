module

public import HP3D.QueryMean

/-! Composition of sheet offsets and identification of the five FCC edge directions. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Move

def join (m n : Move) : Move :=
  ⟨m.flip ^^ n.flip, m.dz + (if m.flip then -n.dz else n.dz),
    m.dx + (if m.flip then -n.dx else n.dx)⟩

theorem via (m : Move) {p : Scene → Prop} (v : ∀ᶠ z in bulk, p z) :
    ∀ᶠ z in bulk, p (m.go z) := m.tends.eventually v

theorem combine (m n : Move) :
    ∀ᶠ z in bulk, n.go (m.go z) = (m.join n).go z := by
  filter_upwards [far m.radius,m.via (far n.radius),far (m.join n).radius] with z a b d
  obtain ⟨c,e,x⟩ := m.info a
  obtain ⟨g,k,y⟩ := n.info b
  obtain ⟨r,u,v⟩ := (m.join n).info d
  have t := face z.i.1
  simp only [go] at g k y
  have f : n.here (m.here z.i) = (m.join n).here z.i := by
    apply Prod.ext
    · apply Slide.unique
      · rw [g,r,faceAt,c,faceAt,faceAt,join]
        cases m.flip <;> cases n.flip <;> simp
      rw [k,u,heightAt,c,e,heightAt,heightAt,join]
      simp only [faceAt,axis]
      split_ifs <;> omega
    apply Nat.cast_injective (R:=ℤ)
    rw [y,v,columnAt,c,x,columnAt,columnAt,join]
    simp only [faceAt,axis]
    split_ifs <;> omega
  simp only [go,f]

theorem undo (m : Move) : ∀ᶠ z in bulk, m.inverse.go (m.go z) = z := by
  filter_upwards [far m.width] with z h
  simp only [go,m.cancel h]

end Move

def root : Move := ⟨false,0,0⟩
def below : Move := ⟨false,1,0⟩
def before : Move := ⟨false,0,-1⟩
def ahead : Move := ⟨false,0,1⟩
def slant : Move := ⟨false,1,-1⟩
def other (w : Way) : Move :=
  ⟨true,if w = .high then -1 else 0,if w = .tilt then -1 else 0⟩

theorem root_eq : ∀ᶠ z in bulk, root.go z = z := by
  filter_upwards [far root.radius] with z h
  obtain ⟨a,b,c⟩ := root.info h
  have e : root.here z.i = z.i := by
    apply Prod.ext
    · exact Slide.unique a (by simpa [root,Move.heightAt,axis] using b)
    apply Nat.cast_injective (R:=ℤ)
    simpa [root,Move.columnAt,axis] using c
  simp only [Move.go,e]

theorem below_eq : ∀ᶠ z in bulk, below.here z.i = nextZ z.i := by
  filter_upwards [far below.radius,interior] with z h v
  obtain ⟨a,b,c⟩ := below.info h
  obtain ⟨_,e,d,_⟩ := z.s.target_ok (active_ok v)
  apply Prod.ext
  · apply Slide.unique (a.trans d.symm)
    rw [b,e,targetZ,Move.heightAt]
    have := face z.i.1
    simp only [below,axis,side]; split <;> omega
  apply Nat.cast_injective (R:=ℤ)
  simpa [below,Move.columnAt,axis,nextZ] using c

theorem other_eq (w : Way) : ∀ᶠ z in bulk, (other w).here z.i = peer w z.i := by
  filter_upwards [far (other w).radius,deep] with z h v
  obtain ⟨a,b,c⟩ := (other w).info h
  obtain ⟨d,e,f⟩ := peer_info v w
  have := face z.i.1
  apply Prod.ext
  · apply Slide.unique (a.trans d.symm)
    rw [b,e,Move.heightAt]
    simp only [other,axis,side]; split_ifs <;> omega
  apply Nat.cast_injective (R:=ℤ)
  rw [c,f,Move.columnAt]
  simp only [other,axis,side]; split_ifs <;> omega

theorem before_eq : ∀ᶠ z in bulk, (before.here z.i).1 = z.i.1 ∧
    ((before.here z.i).2:ℤ) = earlier z.i.1 z.i.2 := by
  filter_upwards [far before.radius] with z h
  obtain ⟨a,b,c⟩ := before.info h
  refine ⟨Slide.unique a (by simpa [before,Move.heightAt,axis] using b),?_⟩
  rw [c,Move.columnAt,earlier]
  have := face z.i.1
  simp only [before,axis,side]; split <;> omega

theorem ahead_eq : ∀ᶠ z in bulk, (ahead.here z.i).1 = z.i.1 ∧
    ((ahead.here z.i).2:ℤ) = later z.i.1 z.i.2 := by
  filter_upwards [far ahead.radius] with z h
  obtain ⟨a,b,c⟩ := ahead.info h
  refine ⟨Slide.unique a (by simpa [ahead,Move.heightAt,axis] using b),?_⟩
  rw [c,Move.columnAt,later]
  have := face z.i.1
  simp only [ahead,axis,side]; split <;> omega

theorem slant_eq : ∀ᶠ z in bulk, slant.here z.i = Fund.diag z.i := by
  filter_upwards [below_eq,before_eq] with z h u
  have f := congrArg Prod.fst h
  exact Prod.ext f (by
    change (before.here z.i).2 = (earlier z.i.1 z.i.2).toNat
    rw [← u.2,Int.toNat_natCast])

theorem above_before : ∀ᶠ z in bulk, ahead.go (slant.go z) = below.go z :=
  slant.combine ahead
theorem after_below : ∀ᶠ z in bulk, before.go (below.go z) = slant.go z :=
  below.combine before

end Scene
end
end HP3D.Profile
