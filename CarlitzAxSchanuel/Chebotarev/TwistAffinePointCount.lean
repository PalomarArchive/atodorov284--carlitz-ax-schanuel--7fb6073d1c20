module

public import CarlitzAxSchanuel.Chebotarev.AffinePointCount
public import CarlitzAxSchanuel.Chebotarev.TwistFiniteChartPoints

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000

/-! # Affine point counts in the twist model (G05b, `θ`-form)

Specializing the generic chart decomposition to the twist `θ`-model identifies finite-chart
rational points with `B[θ]`-algebra homs `O_T →ₐ[B] F` and gives the lower bound
`#X(F) - [T : B(θ)] ≤ #{O_T →ₐ[B] F}` for finite `F`, with the threshold consequence
`#X(F) ≥ |F|/2 + [T : B(θ)] → #{O_T →ₐ[B] F} ≥ |F|/2`. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry CategoryTheory

universe u

section TwistAffineCount

variable {Fq : Type u} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
variable (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
variable (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
  twistCompositum (Fq := Fq) p n K)
variable (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
  Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
    twistConstantsToCompositum (Fq := Fq) p n K
      (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
        (twistConstants (Fq := Fq) p n)) ^ a) d))

/-- **G05b-1 (`θ`-model, `O_T`-hom form).** For finite `F` with a `B`-algebra structure, the
number of `B[θ]`-algebra homs `O_T →ₐ[B] F` is at least the number of `F`-points of the
curve minus `[T : B(θ)]`. -/
theorem natCard_twistCurvePoints_sub_finrank_le_OTAlgHom_of_finite
    (F : Type u) [Field F] [Finite F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F] :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    let eB : LA ≃+* LK :=
      twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
    letI : Algebra LA F := ((algebraMap LK F).comp eB.toRingHom).toAlgebra
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LK) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra LK (integralClosure (Polynomial LK) T) :=
      Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
    Nat.card (curvePoints (B := LA) (T := T) (L := F)
        (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
        (fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ)) -
        Module.finrank LA⟮fixedFieldTheta (Fq := Fq) p n K Δ⟯ T ≤
      Nat.card (integralClosure (Polynomial LK) T →ₐ[LK] F) := by
  classical
  intro T LA LK eB
  let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
  letI : Algebra LA F := ((algebraMap LK F).comp eB.toRingHom).toAlgebra
  letI : Algebra LK T :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
  letI : Algebra LK (integralClosure (Polynomial LK) T) :=
    Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
  let hF : TauCeti.IsFunctionField LA T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hxθ : θ ≠ 0 := fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ
  have hθtr : Transcendental LA θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  have hcount := natCard_curvePoints_sub_finrank_le_algHom_of_finite
    (B := LA) (T := T) (L := F) hF hxθ hθtr
  have hEq : Nat.card (finiteChartRing LA T θ →ₐ[LA] F) =
      Nat.card (integralClosure (Polynomial LK) T →ₐ[LK] F) := by
    rw [← natCard_finiteChartPoints_eq_algHom (B := LA) (T := T) (L := F) hF hxθ]
    exact natCard_twistFiniteChartPoints_eq_OTAlgHom (Fq := Fq)
      p n K a hdiv Δ hΔD F
  rw [hEq] at hcount
  exact hcount

/-- **G05b-2 (`θ`-model, `O_T`-hom form).** If the curve has at least
`|F|/2 + [T : B(θ)]` rational points over finite `F`, then there are at least `|F|/2`
`B[θ]`-algebra homomorphisms `O_T →ₐ[B] F`. -/
theorem half_card_le_natCard_OTAlgHom_of_finite
    (F : Type u) [Field F] [Finite F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcurve : let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
        twistFixedField (Fq := Fq) p n K Δ
      let LA : IntermediateField Fq T := algebraicClosure Fq T
      let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
        twistFixedConstantsField (Fq := Fq) p n K a
      let eB : LA ≃+* LK :=
        twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
      letI : Algebra LA F := ((algebraMap LK F).comp eB.toRingHom).toAlgebra
      Nat.card F / 2 + Module.finrank LA⟮fixedFieldTheta (Fq := Fq) p n K Δ⟯ T ≤
        Nat.card (curvePoints (B := LA) (T := T) (L := F)
          (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
          (fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ))) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LK) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra LK (integralClosure (Polynomial LK) T) :=
      Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
    Nat.card F / 2 ≤ Nat.card (integralClosure (Polynomial LK) T →ₐ[LK] F) := by
  classical
  intro T LK
  let LA : IntermediateField Fq T := algebraicClosure Fq T
  let eB : LA ≃+* LK :=
    twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
  let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
  letI : Algebra LA F := ((algebraMap LK F).comp eB.toRingHom).toAlgebra
  letI : Algebra LK T :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra LK (integralClosure (Polynomial LK) T) :=
    Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
  let hF : TauCeti.IsFunctionField LA T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hxθ : θ ≠ 0 := fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ
  have hθtr : Transcendental LA θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  have hcount := natCard_twistCurvePoints_sub_finrank_le_OTAlgHom_of_finite (Fq := Fq)
    p n K a hdiv Δ hΔD F
  let C : ℕ := Module.finrank LA⟮θ⟯ T
  have hcountC : Nat.card (curvePoints (B := LA) (T := T) (L := F) hF hxθ) - C ≤
      Nat.card (integralClosure (Polynomial LK) T →ₐ[LK] F) := hcount
  have hcurveC : Nat.card F / 2 + C ≤
      Nat.card (curvePoints (B := LA) (T := T) (L := F) hF hxθ) := hcurve
  omega

end TwistAffineCount

end CarlitzAxSchanuel.Chebotarev
