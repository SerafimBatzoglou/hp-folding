module

public import HP3D.DepthEarns

/-! A bit marks a missing outer site. Count neighboring holes at distances one and two with the same running boundary convention. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def holes (l : List Bool) := l.countP id

def near : Bool → List Bool → ℕ
  | _, [] => 0
  | a, b::l => (a && b).toNat + near b l

def far : Bool → Bool → List Bool → ℕ
  | _, _, [] => 0
  | a, b, c::l => (a && c).toNat + far b c l

theorem holes_cons (b : Bool) (l : List Bool) : holes (b::l)=b.toNat+holes l := by
  cases b <;> simp [holes,add_comm]

theorem holes_append (l u : List Bool) : holes (l++u)=holes l+holes u := by
  simp [holes]

theorem triples (l : List Bool) (a b : Bool) :
    2*near b l + (a && b).toNat ≤ holes l + far a b l + b.toNat := by
  induction l generalizing a b with
  | nil => cases a <;> cases b <;> decide
  | cons c l ih =>
    rw [near,far,holes_cons]
    specialize ih b c
    cases a <;> cases b <;> cases c <;> simp only [Bool.and_false,Bool.and_true,
      Bool.toNat_false,Bool.toNat_true] at * <;> omega

def ribbon (n : ℕ) (a b : Bool) := a::(List.replicate n false ++ [b])

theorem ribbon_size (n : ℕ) (a b : Bool) : (ribbon n a b).length=n+2 := by
  simp [ribbon]

theorem ribbon_holes (n : ℕ) (a b : Bool) : holes (ribbon n a b)=a.toNat+b.toNat := by
  have z : holes (List.replicate n false)=0 := by
    induction n <;> simp_all [List.replicate_succ,holes]
  rw [ribbon,holes_cons,holes_append,z,holes_cons]
  simp [holes]

theorem ribbon_near (n : ℕ) (a b p : Bool) (l : List Bool) (h : (a && b) = false ∨ n=0) :
    near p (ribbon n a b++l)=(p && a).toNat+(a && b).toNat+near b l := by
  have z (q : Bool) (m : ℕ) : near q (List.replicate (m+1) false ++ b::l)=near b l := by
    induction m generalizing q with
    | zero => simp [near]
    | succ m ih => rw [List.replicate_succ,List.cons_append,near,ih]; simp
  simp only [ribbon,List.cons_append,List.append_assoc,List.nil_append,near]
  cases n with
  | zero => simp [near,add_assoc]
  | succ n => rw [z,h.resolve_right (by omega)]; simp

end HP3D.Profile.Runs.Skew
