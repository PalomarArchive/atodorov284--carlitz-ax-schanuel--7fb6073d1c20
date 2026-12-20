module

public import CarlitzAxSchanuel.Defs

@[expose] public section

set_option warningAsError false

/-!
# The separation lemma

Frobenius-normalized form of the separation lemma at finite primes.
-/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- `x ∈ K` is integral at the prime `P` of `O_K = integralClosure 𝔽_q[θ] K`: it is a quotient
`a/b` with `a, b ∈ O_K` and `b ∉ P`. -/
def IntegralAt (P : Ideal (integralClosure Fq[X] K)) (x : K) : Prop :=
  ∃ a b : integralClosure Fq[X] K, b ∉ P ∧ (b : K) * x = a

variable (Fq K) in
/-- `kₑ = 𝔽_q(θ^{p^m})`: the image of `k` under the `p^m`-th power map, as a subfield of `K`. -/
noncomputable def kPow (p m : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
  ((iterateFrobenius K p m).comp (algebraMap (RatFunc Fq) K)).fieldRange

-- `separation_normalized` (L2.S4) is stated and proved in `Arithmetic/SeparationProof.lean`.

end CarlitzAxSchanuel.Arithmetic
