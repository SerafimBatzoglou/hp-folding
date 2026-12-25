import Review.Statement
import CubicHP.APXHardness

namespace HPReview
open CubicHP NPComplete.CookLevin

variable {U V W : Type} {src : U → Tape} {dst : V → Tape} {fn : U → V}

/-- Extract exactly the result tape and step bound of the given machine. -/
theorem timings (h : Machine.Poly src dst fn) (e : W → U) :
    poly (fun w => src (e w)) (fun w => dst (fn (e w))) := by
  obtain ⟨h⟩ := h
  exact ⟨h.time, h.Λ, h.ΛInhabited.default, h.M, h.S, h.supports, fun w => h.outputsFun (e w)⟩

theorem timed (h : Machine.Poly src dst fn) :
    poly src (fun a => dst (fn a)) := timings h id

theorem untimed (h : Machine.Computes src dst fn) :
    computable src (fun a => dst (fn a)) := by
  obtain ⟨h⟩ := h
  refine ⟨h.Λ, h.ΛInhabited.default, h.M, h.S, h.supports, ?_⟩
  intro a
  obtain ⟨q,t,run⟩ := h.outputsFun a
  exact ⟨q,t,trivial,run⟩

/-- Conversely, supply the finite support, halting run and polynomial to the
    source interface. No extra effectiveness condition is placed on the source. -/
theorem inputMachine (h : poly src (fun a => dst (fn a))) : Machine.Poly src dst fn := by
  obtain ⟨p,Q,q,M,s,h₁,h₂⟩ := h
  let : Inhabited Q := ⟨q⟩
  classical
  exact ⟨⟨⟨Q,M,s,h₁⟩,p,h₂⟩⟩

def task (S : Source) : Machine.Task :=
  ⟨S.valid,S.accepts,S.value,S.maximize⟩

theorem source (S : Source) (h : inAPX S) : Nonempty (task S).Approximation := by
  obtain ⟨⟨P,len⟩,test,score,A,seed,pos,alg,good⟩ := h
  refine ⟨⟨⟨P,len,inputMachine test,inputMachine score⟩,A,pos,seed,inputMachine alg,?_⟩⟩
  intro x
  refine ⟨(good x).1,?_⟩
  intro z hz
  simp only [one_mul]
  exact (good x).2 z hz

end HPReview
