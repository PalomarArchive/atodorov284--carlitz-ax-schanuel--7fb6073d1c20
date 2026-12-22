module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.GaloisModel
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Transfer integral-away data to a finite Galois model

The generic transfer lemma applies to each prime of the integral closure lying above a
base prime. This file exposes that result with the mixed-rank model and embedding parameters.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

/-- An element of a finite model is integral at every prime above `π` whenever its image
in `K` is integral away from `π`. This holds for every irreducible `π`, hence in particular for
all sufficiently large degree primes in the applications. -/
theorem integralAt_of_integralAway_model (E : Type*) [Field E]
    [Algebra (RatFunc Fq) E] [Algebra Fq[X] E]
    [IsScalarTower Fq[X] (RatFunc Fq) E] [FiniteDimensional (RatFunc Fq) E]
    (ι : E →ₐ[RatFunc Fq] K) {π : Fq[X]} (hπ : Irreducible π)
    (x : E) (hx : CarlitzAxSchanuel.IntegralAway π (ι x))
    (P : Ideal (integralClosure Fq[X] E)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] E)) = Ideal.span {π}) :
    IntegralAt P x := by
  exact CarlitzAxSchanuel.integralAt_of_integralAway
    (Fq := Fq) (K := K) (E := E) ι hπ x hx P hPπ

end CarlitzAxSchanuel
