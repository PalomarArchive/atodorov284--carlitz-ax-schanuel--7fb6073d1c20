module

public import CarlitzAxSchanuel.Chebotarev.TwistFunctionFieldData
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

@[expose] public section

/-! # The Tau Ceti two-chart curve model for the twist fixed field (G02a-1b)

Using the function-field data of G02a-1a, we instantiate
`TauCeti.AlgebraicGeometry.twoChartModel` for `T / B`, where `B = algebraicClosure Fq T`.
The resulting scheme is a curve over `B` (`IsCurveOver B`) and its function field is
`B`-isomorphic to `T`. -/

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **G02a-1b.** Existence of the two-chart curve model for `T / B`. -/
theorem exists_twoChartModel_twistFixed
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
       ∃ (x : T), ∃ (_hxt : Transcendental B x), ∃ (hx : x ≠ 0),
         (let hFB : TauCeti.IsFunctionField B T :=
            isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
          let X := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T)
            hFB (x := x) hx
          X.IsCurveOver B ∧ Nonempty (X.functionField ≃ₐ[B] T))) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hDc, _hFB, _hfin, _hperf, _hcard, hdata⟩ :=
    exists_functionFieldData_twistFixed (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hDc, ?_⟩
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
    IntermediateField.fixedField (Subgroup.zpowers Δ)
  let B : IntermediateField Fq T := algebraicClosure Fq T
  obtain ⟨x, hxt, hxne, _hfinx⟩ := hdata
  refine ⟨x, hxt, hxne, ?_⟩
  let hF : TauCeti.IsFunctionField B T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
  let X := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T) hF (x := x) hxne
  refine ⟨?_, ⟨?_⟩⟩
  · exact TauCeti.AlgebraicGeometry.twoChartModel.isCurveOver (hF := hF) (hx := hxne) hxt
  · exact TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv (hF := hF) (hx := hxne) hxt

end CarlitzAxSchanuel.Chebotarev
