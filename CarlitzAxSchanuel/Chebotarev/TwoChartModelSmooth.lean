module

public import CarlitzAxSchanuel.Chebotarev.TwistFunctionFieldData
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! # G03a-1: smoothness of relative dimension one of the instantiated model

Over a perfect field `B`, the Tau Ceti two-chart model of an algebraic function field is
smooth of relative dimension one over `B`
(`TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField`).
For `T / B` with `B = algebraicClosure Fq T`, `B` is finite (hence perfect), so this gives
the smoothness transfer. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial AlgebraicGeometry

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Smoothness of the Tau Ceti two-chart model over a perfect field `B`. -/
theorem smoothOfRelativeDimension_one_twoChartModel
    {B T : Type u} [Field B] [Field T] [Algebra B T] [PerfectField B]
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) :
    SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T) hF (x := x) hx ↘
        Spec (.of B)) :=
  TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField
    (hF := hF) (hx := hx) hxt

/-- **G03a-1.** The instantiated two-chart model of `T / B` is smooth of relative
dimension one over `B`. -/
theorem exists_twoChartModel_smooth_twistFixed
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
       ∃ (x : T) (hx : x ≠ 0) (_hxt : Transcendental B x),
         PerfectField B ∧
           SmoothOfRelativeDimension 1
             (TauCeti.AlgebraicGeometry.twoChartModel
               (k := B) (F := T) hF (x := x) hx ↘ Spec (.of B))) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hD, hF, _hFin, hPerf, _hcard, x, hxt, hxne, _hfin⟩ :=
    exists_functionFieldData_twistFixed (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hD, x, hxne, hxt, hPerf, ?_⟩
  exact smoothOfRelativeDimension_one_twoChartModel hF hxne hxt

end CarlitzAxSchanuel.Chebotarev
