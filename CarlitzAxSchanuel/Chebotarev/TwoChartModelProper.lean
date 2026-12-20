module

public import CarlitzAxSchanuel.Chebotarev.TwistCurveModel
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! # G02b-1: properness of the instantiated two-chart model

The Tau Ceti two-chart model is proper over its base for every nonzero parameter `x`
(`TauCeti.AlgebraicGeometry.twoChartModel.isProper`). This file transfers the statement to the
instantiated model for `T / B`. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial AlgebraicGeometry

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Properness of the Tau Ceti two-chart model over `B`. -/
theorem isProper_twoChartModel_functionField
    {B T : Type u} [Field B] [Field T] [Algebra B T]
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0) :
    IsProper (TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T) hF (x := x) hx ↘
      Spec (.of B)) :=
  TauCeti.AlgebraicGeometry.twoChartModel.isProper (hF := hF) (hx := hx)

/-- **G02b-1.** The instantiated two-chart model of `T / B` is proper over `B`. -/
theorem exists_twoChartModel_isProper_twistFixed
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
       let hF : TauCeti.IsFunctionField B T :=
         isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
       ∃ (x : T) (hx : x ≠ 0),
         IsProper (TauCeti.AlgebraicGeometry.twoChartModel
           (k := B) (F := T) hF (x := x) hx ↘ Spec (.of B))) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hD, x, _hxt, hxne, _hcurve⟩ :=
    exists_twoChartModel_twistFixed (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hD, x, hxne, ?_⟩
  exact isProper_twoChartModel_functionField
    (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ) hxne

end CarlitzAxSchanuel.Chebotarev
