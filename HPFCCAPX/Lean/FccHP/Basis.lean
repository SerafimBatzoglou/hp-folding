module

public import FccHP.Trace

/-! The normal, the axial direction and any common-neighbor direction
form an integral basis of the FCC lattice. -/
@[expose] public section
namespace FccHP

variable {x y d v p q u : Site} {R : ℕ}

def digit (x : Site) : Finset Site := {0,x,-x}

def UnitRep (d v p t : Site) : Prop :=
  ∃ a ∈ digit d, ∃ b ∈ digit v, ∃ c ∈ digit p, t = a + b + c

instance (d v p t : Site) : Decidable (UnitRep d v p t) := by unfold UnitRep; infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
theorem Frame.units (b : Frame d v p q) {s : Site} (a : Lane d s) :
    UnitRep d v s (1,1,0) ∧ UnitRep d v s (1,0,1) ∧ UnitRep d v s (0,1,1) := by
  have test : ∀ i ∈ dirs, ∀ j ∈ dirs, ¬ Touch i j → ¬ Touch i (-j) →
      ∀ k ∈ dirs, k-i ∈ dirs →
        UnitRep i j k (1,1,0) ∧ UnitRep i j k (1,0,1) ∧ UnitRep i j k (0,1,1) := by
    decide +kernel
  exact test _ b.normal _ b.axis b.orth b.orth' _ a.up a.shifted

theorem Frame.axial_cases (b : Frame d v p q) (e : u ∈ dirs) :
    u = v ∨ u = -v ∨ u = d ∨ u = -d ∨ Lane d u ∨ Lane d (-u) := by
  have test : ∀ i ∈ dirs, ∀ j ∈ dirs, ¬ Touch i j → ¬ Touch i (-j) →
      ∀ k ∈ dirs, k = j ∨ k = -j ∨ k = i ∨ k = -i ∨ k-i ∈ dirs ∨ -k-i ∈ dirs := by
    decide +kernel
  rcases test _ b.normal _ b.axis b.orth b.orth' _ e with a|a|a|a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨b.normal,e,a⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨b.normal,dir_neg e,a⟩))))

def Small (r : ℕ) (a : ℤ) := -(r : ℤ) ≤ a ∧ a ≤ (r : ℤ)

def Rep (d v p : Site) (r : ℕ) (t : Site) :=
  ∃ a b c : ℤ, Small r a ∧ Small r b ∧ Small r c ∧ t = a • d + b • v + c • p

theorem digit_mul {a : ℤ} (h : Small R a) (l : y ∈ digit x) :
    ∃ i : ℤ, Small R i ∧ a • y = i • x := by
  simp only [digit,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl|rfl|rfl
  · exact ⟨0,by unfold Small; omega,by simp⟩
  · exact ⟨a,h,rfl⟩
  · exact ⟨-a,by unfold Small at *; omega,by rw [neg_zsmul,zsmul_neg]⟩

theorem UnitRep.scale (b : UnitRep d v p x) {a : ℤ} (h : Small R a) :
    Rep d v p R (a • x) := by
  obtain ⟨l,i,m,j,n,k,rfl⟩ := b
  obtain ⟨r,r',u'⟩ := digit_mul h i
  obtain ⟨s,s',v'⟩ := digit_mul h j
  obtain ⟨t,t',w'⟩ := digit_mul h k
  exact ⟨r,s,t,r',s',t',by rw [zsmul_add,zsmul_add,u',v',w']⟩

theorem Rep.add {S : ℕ} (a : Rep d v p R x) (b : Rep d v p S y) :
    Rep d v p (R+S) (x+y) := by
  obtain ⟨l,m,n,i,j,k,rfl⟩ := a
  obtain ⟨r,s,t,u',v',w',rfl⟩ := b
  refine ⟨l+r,m+s,n+t,?_,?_,?_,?_⟩
  · unfold Small at *; omega
  · unfold Small at *; omega
  · unfold Small at *; omega
  · rw [add_zsmul,add_zsmul,add_zsmul]; abel

theorem Frame.basis (b : Frame d v p q) {s : Site} (l : Lane d s)
    (h : OnFCC x) (k : OnFCC y) (near : y ∈ box R x) : Rep d v s (6*R) (y-x) := by
  let z := y-x
  let a := (z.1+z.2.1-z.2.2)/2
  let c := (z.1-z.2.1+z.2.2)/2
  let t := (-z.1+z.2.1+z.2.2)/2
  have bounds : Small (2*R) a ∧ Small (2*R) c ∧ Small (2*R) t ∧
      z.1 = a+c ∧ z.2.1 = a+t ∧ z.2.2 = c+t := by
    simp only [box,band,Finset.mem_product,Finset.mem_Icc] at near
    unfold OnFCC at h k
    simp only [Small,a,c,t,z,Prod.fst_sub,Prod.snd_sub]
    omega
  obtain ⟨m,n,o,l1,l2,l3⟩ := bounds
  have eq : z = a • ((1,1,0) : Site) + c • ((1,0,1) : Site) + t • ((0,1,1) : Site) := by
    apply Prod.ext
    · simpa [zsmul_eq_mul] using l1
    apply Prod.ext
    · simpa [zsmul_eq_mul] using l2
    · simpa [zsmul_eq_mul] using l3
  obtain ⟨u1,u2,u3⟩ := b.units l
  change Rep _ _ _ _ z
  rw [eq,show 6*R = 2*R+2*R+2*R by omega]
  exact ((u1.scale m).add (u2.scale n)).add (u3.scale o)

end FccHP
