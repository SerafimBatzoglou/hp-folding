module
public import TriAPX.LocationTime

/-! Test the input length and every code, and compute the signed
coordinates on each prefix of the direction string. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack Program Finset
variable {U V R : Type} {k : U → R} {x : U → Tape} {y : U → Candidate} {n : U → ℕ} {w : U → Word}

theorem access (h : Fast k x (fun u => binary (y u))) (a : Count k x n) :
    Selects k x (fun u => loadBit (y u) (n u)) := by
  have t := (h.discard a).inspect (fun b => b.getD false)
  have s : Fast k x (fun u => [finTwoEquiv (loadBit (y u) (n u))]) := by
    apply t.congr
    intro u
    simp only [List.head?_drop,binary,List.getElem?_map,loadBit]
    cases (y u)[n u]? <;> rfl
  simpa only [finTwoEquiv.symm_apply_apply] using (Selects.bit s).map finTwoEquiv.symm

theorem blockTime (h : Fast k x (fun u => binary (y u))) (a : Count k x n) :
    Selects k x (fun u => blockAt (y u) (n u)) := by
  have i := (Count.const _ _ 3).mul a
  exact ((access h i).pair ((access h i.succ).pair (access h i.succ.succ))).map
    (fun b => axis b.1 b.2.1 b.2.2)

theorem stepTime (h : Fast k x (fun u => binary (y u))) (a : Count k x n) :
    Location k x (fun u => stepAt (y u) (n u)) :=
  let s := blockTime h a
  ⟨Signed.pick s (fun _ b => (b.getD 0).1) (fun _ => .const _ _ _),
   Signed.pick s (fun _ b => (b.getD 0).2) (fun _ => .const _ _ _)⟩

theorem filledTime (h : Fast k x (fun u => binary (y u))) (a : Count k x n) :
    Check k x (fun u => filled (y u) (n u)) := by
  apply (Check.eq ((Count.len h).congr (fun u => binary_length (y u)))
    ((Count.const k x 3).mul a)).and
  apply Check.all (fun u => CubicHP.Amplify.Numbering.fin (n u))
    (fun u i => (blockAt (y u) i.val).isSome = true) a
  intro W f z j src idx
  exact ⟨_,(blockTime (src.trans (h.pull f)) idx).truth Option.isSome,fun _ => Iff.rfl⟩

def path (w : Word) (y : Candidate) (i : Idx w) := ∑ j ∈ range i.val, stepAt y j

theorem pathTime (h : Fast k x (fun u => binary (y u))) :
    Positions k x (fun u => path (w u) (y u)) := by
  intro W f z i src idx
  have b := src.trans (h.pull f)
  constructor
  · simp only [path,Prod.fst_sum]
    exact Signed.prefix idx (fun t j => (stepAt (y (f t)) j).1)
      (fun _ g _ _ s d => (stepTime (s.trans (b.pull g)) d).hor)
  simp only [path,Prod.snd_sum]
  exact Signed.prefix idx (fun t j => (stepAt (y (f t)) j).2)
    (fun _ g _ _ s d => (stepTime (s.trans (b.pull g)) d).ver)

end TriAPX.Binary
