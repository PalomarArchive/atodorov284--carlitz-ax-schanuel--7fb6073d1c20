module

public import CarlitzAxSchanuel.Chebotarev.IntegralClosureExtension

@[expose] public section

/-! # Extending affine evaluations from `O_T` to `O_L` (T05a-2)

Specializing `IntegralClosureExtension.exists_ringHom_extend_integralClosure` to the twist
compositum, every homomorphism from `O_T = integralClosure B[θ] T` to an algebraically closed
field extends to `O_L = integralClosure D[θ] L`. In particular, a `B[θ]`-algebra evaluation
`O_T → F_{q^(am)} → AlgebraicClosure F_{q^(am)}` extends to a `B[θ]`-compatible homomorphism
`O_L → AlgebraicClosure F_{q^(am)}`. -/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

/-- **T05a-2.** Extension of an `O_T`-homomorphism to `O_L` into an algebraically closed
field. -/
theorem exists_twistIntegralClosure_evaluation_extend
    (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
        (Fq := Fq) p n K a Δ hΔD
    letI : IsScalarTower (twistConstants (Fq := Fq) p n)
        (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
    (φ : integralClosure (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) →+* Ω) →
    ∃ ψ : integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) →+* Ω,
      ψ.comp (integralClosureMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
        (D := twistConstants (Fq := Fq) p n)
        (T := twistFixedField (Fq := Fq) p n K Δ)
        (L := twistCompositum (Fq := Fq) p n K)
        (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD)) = φ := by
  classical
  intro φ
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower (twistConstants (Fq := Fq) p n)
      (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  haveI : Algebra.IsIntegral (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) := by
    apply Algebra.IsIntegral.of_finite
  exact exists_ringHom_extend_integralClosure
    (B := twistFixedConstantsField (Fq := Fq) p n K a)
    (D := twistConstants (Fq := Fq) p n)
    (T := twistFixedField (Fq := Fq) p n K Δ)
    (L := twistCompositum (Fq := Fq) p n K)
    (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) Ω φ

end CarlitzAxSchanuel.Chebotarev
