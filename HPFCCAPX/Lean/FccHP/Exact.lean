module

public import FccHP.Confine

/-! In the equality case every two letters are precisely the white
and black sites of a single normal pair. The axial choices between
pairs remain free. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N n i k : ℕ} {z t j b r : ℤ}
  {path : ℕ → Site}

namespace Panel
variable (a : f.Panel N)

theorem inside_travel (sz : Margin N n z) (sj : Margin N n j)
    (walk : f.Alternating n path) (first : a.Pair z j (path 0))
    {L U : ℤ} (c : a.Confined L U n path) (h : i < n) :
    ∃ s v, L ≤ s ∧ s ≤ U ∧ Within z j s v i ∧ a.Pair s v (path i) := by
  obtain ⟨s,v,lo,up,e⟩ := c i h
  obtain ⟨s',v',d,g⟩ := a.travel sz sj first walk h
  obtain ⟨rfl,rfl⟩ := a.unique e g
  exact ⟨s,v,lo,up,d,e⟩

theorem axial_same (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    {x y : Site} (s : a.Pair z j x) (e : a.Pair z b y) (o : y ∈ f.opps x) : j = b := by
  rcases a.step sz sj s o with h|⟨_,h|h⟩|⟨_,h|h⟩
  · exact (a.unique h e).2
  · have := (a.unique (h.symm ▸ a.down_pair (z+1) j : a.Pair (z+1) j y) e).1; omega
  · have := (a.unique (h.symm ▸ a.down_pair (z+1) (j-1) : a.Pair (z+1) (j-1) y) e).1; omega
  · have := (a.unique (h.symm ▸ a.up_pair (z-1) j : a.Pair (z-1) j y) e).1; omega
  · have := (a.unique (h.symm ▸ a.up_pair (z-1) (j+1) : a.Pair (z-1) (j+1) y) e).1; omega

def ByPairs (n : ℕ) (path : ℕ → Site) (row : ℕ → ℤ) :=
  ∀ i : ℕ, 2*i+1 < n → ∃ v, path (2*i) = a.outer (row i) v ∧ path (2*i+1) = a.base (row i) v

theorem exact_pairs (sz : Margin N n z) (sj : Margin N n j)
    (walk : f.Alternating n path) (first : path 0 = a.outer z j)
    {L U : ℤ} (c : a.Confined L U n path) {width : ℤ}
    (lower : a.Minimum n path width) (eq : (n : ℤ) = 2*width)
    (order : ℕ → ℤ) (identify : ∀ r, L ≤ r → r ≤ U → ∀ i : ℕ,
      2*a.height z+z - (2*a.height r+r) = i → r = order i) :
    a.ByPairs n path order := by
  have mz : Small N z := by unfold Margin at sz; unfold Small; omega
  have mj : Small N j := by unfold Margin at sj; unfold Small; omega
  intro h len
  have info (i : ℕ) (m : i < n) :
      ∃ s v, -(N : ℤ) < s ∧ s < N ∧ -(N : ℤ) < v ∧ v < N ∧ L ≤ s ∧ s ≤ U ∧
        ((path i = a.base s v ∧ 2*(2*a.height z+z-(2*a.height s+s))+1 = i) ∨
         (path i = a.outer s v ∧ 2*(2*a.height z+z-(2*a.height s+s)) = i)) := by
    obtain ⟨s,v,lo,up,d,e⟩ := a.inside_travel sz sj walk (.inr first) c m
    have clock := lower.2 eq i m
    rw [first,a.clock_outer mz mj] at clock
    unfold Margin at sz sj
    unfold Within at d
    have ms : Small N s := by unfold Small; omega
    have mv : Small N v := by unfold Small; omega
    refine ⟨s,v,by omega,by omega,by omega,by omega,lo,up,?_⟩
    rcases e with b'|w'
    · rw [b',a.clock_base ms mv] at clock
      exact .inl ⟨b',by omega⟩
    · rw [w',a.clock_outer ms mv] at clock
      exact .inr ⟨w',by omega⟩
  obtain ⟨s,v,ls,us,lv,uv,lo,up,even⟩ := info (2*h) (by omega)
  obtain ⟨s',v',_,_,_,_,lo',up',odd⟩ := info (2*h+1) len
  rcases even with ⟨_,bad⟩|⟨ev,val⟩
  · omega
  rcases odd with ⟨od,val'⟩|⟨_,bad⟩
  · have hr := identify s lo up h (by omega)
    have hr' := identify s' lo' up' h (by omega)
    have e := hr'.trans hr.symm
    clear hr'
    subst s'
    have same := a.axial_same (z := s) (j := v) (b := v') ⟨ls,us⟩ ⟨lv,uv⟩
      (.inr ev) (.inl od) (walk _ len)
    subst v'
    exact ⟨v,by rw [← hr]; exact ev,by rw [← hr]; exact od⟩
  · omega

end Panel
namespace Rising
open Panel
variable {x d v p q : Site} {l u : ℤ → ℤ} (a : f.Rising x d v p q N k l u)

theorem top_exact (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n t) (sj : Margin N n j) (walk : f.MarkedPath n path) (long : 5 ≤ n)
    (start : path 0 = a.slab.top.outer t j) (last : path (n-1) = a.slab.top.base (z+1) b)
    (eq : (n : ℤ) = 2*(t-z)) : a.slab.top.ByPairs n path (fun i => t-i) := by
  apply a.slab.top.exact_pairs sz sj walk.alternating start
    (a.top_confined mz mt h sz sj walk long start)
    (a.top_span mz mt h sz sj walk.alternating (by omega) start last) eq
  intro r lo hi i val
  have e := (a.strip_heights mz mt h).1 r (by omega) hi
  change 2*u t+t-(2*u r+r) = i at val
  omega

theorem bottom_exact (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n z) (sj : Margin N n j) (walk : f.MarkedPath n path) (long : 5 ≤ n)
    (start : path 0 = a.slab.bottom.outer z j) (last : path (n-1) = a.slab.bottom.base (t-1) b)
    (eq : (n : ℤ) = 2*(t-z)) : a.slab.bottom.ByPairs n path (fun i => z+i) := by
  apply a.slab.bottom.exact_pairs sz sj walk.alternating start
    (a.bottom_confined mz mt h sz sj walk long start)
    (a.bottom_span mz mt h sz sj walk.alternating (by omega) start last) eq
  intro r lo hi i val
  have e := (a.strip_heights mz mt h).2 r lo (by omega)
  change 2*(0-z-l z)+z-(2*(0-r-l r)+r) = i at val
  omega

end Rising
end FccHP.Fold
