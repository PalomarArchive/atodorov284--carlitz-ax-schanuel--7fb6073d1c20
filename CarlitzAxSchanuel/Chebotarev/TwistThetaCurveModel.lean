module

public import CarlitzAxSchanuel.Chebotarev.TwistCurveModel
public import CarlitzAxSchanuel.Chebotarev.FixedFieldThetaDegree
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # The two-chart model with model parameter `θ` (G02a-1b/G02a-2 input)

The function-field data of G02a-1a permits choosing the rational parameter `θ = X` of
`F_q(θ)` in `T = L ^ <Δ>`. This file constructs the Tau Ceti two-chart model with this
explicit parameter; its finite chart is the spectrum of the integral closure of `B[θ]`
in `T`, matching the `O_T` of `ConstantBaseChange.lean`. -/

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The image of `θ = X` in the fixed field `T`. -/
noncomputable def fixedFieldTheta
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    IntermediateField.fixedField (Subgroup.zpowers Δ) :=
  ⟨algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X,
    mem_fixedField_zpowers_of_fixed Δ (by
      -- Δ fixes RatFunc.X
      have h := Δ.commutes (RatFunc.X : RatFunc Fq)
      exact h)⟩

/-- `θ` is nonzero in `T`. -/
theorem fixedFieldTheta_ne_zero
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    fixedFieldTheta (Fq := Fq) p n K Δ ≠ 0 := by
  intro h
  have hval : algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X = 0 :=
    congrArg Subtype.val h
  have hX : (RatFunc.X : RatFunc Fq) = 0 := by
    apply (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K)).injective
    simpa using hval
  exact RatFunc.X_ne_zero hX

/-- `θ` is transcendental over the full constant field `B = algebraicClosure Fq T`. -/
theorem fixedFieldTheta_transcendental
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    let T := IntermediateField.fixedField (Subgroup.zpowers Δ)
    let B : IntermediateField Fq T := algebraicClosure Fq T
    Transcendental B (fixedFieldTheta (Fq := Fq) p n K Δ) := by
  classical
  intro T B
  let L := twistCompositum (Fq := Fq) p n K
  have hXk : Transcendental Fq (RatFunc.X : RatFunc Fq) := by
    rw [← RatFunc.algebraMap_X (K := Fq),
      transcendental_algebraMap_iff (RatFunc.algebraMap_injective Fq)]
    exact Polynomial.transcendental_X Fq
  have hθL : Transcendental Fq (algebraMap (RatFunc Fq) L RatFunc.X) := by
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc Fq) L).injective]
    exact hXk
  have hinjTL : Function.Injective (algebraMap T L) := fun a b h => Subtype.ext h
  haveI hSTLT : IsScalarTower Fq T L := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    apply Subtype.ext
    rfl
  have hθT : Transcendental Fq (fixedFieldTheta (Fq := Fq) p n K Δ : T) := by
    apply (transcendental_algebraMap_iff hinjTL).mp
    change Transcendental Fq (algebraMap (RatFunc Fq) L RatFunc.X)
    exact hθL
  haveI : FaithfulSMul Fq B := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    apply (algebraMap Fq T).injective
    exact congrArg Subtype.val h
  have hBalg : Algebra.IsAlgebraic Fq B := by
    constructor
    intro x
    exact (Subalgebra.isAlgebraic_iff_isAlgebraic_val (S := B.toSubalgebra) (x := x)).mpr
      (mem_algebraicClosure_iff'.mp x.2).isAlgebraic
  exact (Algebra.IsAlgebraic.transcendental_iff Fq B).mp hθT

/-- **G02a-1b/G02a-2.** The two-chart model of `T / B` for the explicit parameter `θ`. -/
theorem exists_twoChartModel_theta_twistFixed
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
              (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) ∧
      (let T : IntermediateField (RatFunc Fq)
          (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
          IntermediateField.fixedField (Subgroup.zpowers Δ)
       let B : IntermediateField Fq T := algebraicClosure Fq T
       let θ : T := fixedFieldTheta (Fq := Fq) p (a * orderOf σ) K Δ
       ∃ (hθne : θ ≠ 0), ∃ (_hθtr : Transcendental B θ),
         (let hFB : TauCeti.IsFunctionField B T :=
            isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
          let X := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T)
            hFB (x := θ) hθne
          X.IsCurveOver B ∧ Nonempty (X.functionField ≃ₐ[B] T) ∧
            FiniteDimensional B⟮θ⟯ T)) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hDc, _hFB, _hfin, _hperf, _hcard, _hdata⟩ :=
    exists_functionFieldData_twistFixed (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hDc, ?_⟩
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
    IntermediateField.fixedField (Subgroup.zpowers Δ)
  let B : IntermediateField Fq T := algebraicClosure Fq T
  let θ : T := fixedFieldTheta (Fq := Fq) p (a * orderOf σ) K Δ
  have hθne : θ ≠ 0 := fixedFieldTheta_ne_zero (Fq := Fq) p (a * orderOf σ) K Δ
  have hθtr : Transcendental B θ := fixedFieldTheta_transcendental (Fq := Fq) p (a * orderOf σ) K Δ
  refine ⟨hθne, hθtr, ?_⟩
  let hF : TauCeti.IsFunctionField B T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
  let X := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T) hF (x := θ) hθne
  refine ⟨?_, ⟨?_⟩, ?_⟩
  · exact TauCeti.AlgebraicGeometry.twoChartModel.isCurveOver (hF := hF) (hx := hθne) hθtr
  · exact TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv (hF := hF) (hx := hθne) hθtr
  · exact hF.finiteDimensional_adjoin hθtr

end CarlitzAxSchanuel.Chebotarev
