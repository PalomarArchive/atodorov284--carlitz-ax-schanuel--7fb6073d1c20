module

public import CarlitzAxSchanuel.Chebotarev.TwistThetaCurveModel
public import CarlitzAxSchanuel.Chebotarev.TwoChartModelProper
public import CarlitzAxSchanuel.Chebotarev.TwoChartModelSmooth
public import CarlitzAxSchanuel.Chebotarev.IsAlgebraicallyClosedInFixedField
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
public import TauCeti.FieldTheory.Separable.Regular
public import TauCeti.RingTheory.TensorProduct.Reduced

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

namespace CarlitzAxSchanuel.Chebotarev

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

universe u

/-- Over a perfect field, the smooth proper two-chart model of a function field is
geometrically integral when the base field is algebraically closed in the function field. -/
theorem geometricallyIntegral_of_exactConstants
    {k F : Type u} [Field k] [Field F] [Algebra k F] [PerfectField k]
    {hF : TauCeti.IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) (hconst : IsIntegrallyClosedIn k F) :
    GeometricallyIntegral
      (TauCeti.AlgebraicGeometry.twoChartModel hF (x := x) hx ↘ Spec (.of k)) := by
  let X := TauCeti.AlgebraicGeometry.twoChartModel (k := k) (F := F) hF (x := x) hx
  let f := X ↘ Spec (.of k)
  have hX : IsIntegrallyClosedIn k X.functionField :=
    TauCeti.AlgebraicGeometry.twoChartModel.isIntegrallyClosedIn_functionField (hF := hF) (hx := hx) hxt hconst
  have hSpec : GeometricallyIrreducible
      (Spec.map (CommRingCat.ofHom (algebraMap k X.functionField))) := by
    rw [GeometricallyIrreducible.eq_geometrically,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro K _ _
    have hTensor : IsDomain (X.functionField ⊗[k] K) :=
      TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hX K
    exact (pullbackSpecIso k X.functionField K).hom.homeomorph.irreducibleSpace_iff.mpr
      inferInstance
  have hGeneric : GeometricallyIrreducible
      (X.fromSpecStalk (genericPoint X) ≫ f) := by
    dsimp only [f]
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    infer_instance
  have hIrr : GeometricallyIrreducible f :=
    TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
      (X.fromSpecStalk (genericPoint X)) f
  have hRelative : SmoothOfRelativeDimension 1 f :=
    TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField
      (hF := hF) (hx := hx) hxt
  have hSmooth : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral f

/-- The full constant field `algebraicClosure k F` is integrally closed in `F`. -/
theorem isIntegrallyClosedIn_algebraicClosure
    {k F : Type*} [Field k] [Field F] [Algebra k F] :
    IsIntegrallyClosedIn (algebraicClosure k F) F := by
  classical
  let B : IntermediateField k F := algebraicClosure k F
  haveI : Algebra.IsAlgebraic k B := by
    constructor
    intro x
    exact (Subalgebra.isAlgebraic_iff_isAlgebraic_val (S := B.toSubalgebra) (x := x)).mpr
      (mem_algebraicClosure_iff'.mp x.2).isAlgebraic
  haveI : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).mpr
    (algebraMap k B).injective
  have hbot : algebraicClosure B F = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hxalgB : IsAlgebraic B x := (mem_algebraicClosure_iff (F := B) (E := F)).mp hx
    have hxalgk : IsAlgebraic k x :=
      IsAlgebraic.restrictScalars (R := k) (S := B) (A := F) hxalgB
    have hxmem : x ∈ B := (mem_algebraicClosure_iff (F := k) (E := F)).mpr hxalgk
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, hxmem⟩, rfl⟩
  exact (TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn).mp hbot

variable {Fq : Type*} [Field Fq] [Fintype Fq]

theorem exists_twoChartModel_hasseWeil_geometric_hypotheses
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
       ∃ (hθne : θ ≠ 0) (_hθtr : Transcendental B θ),
         let hF : TauCeti.IsFunctionField B T :=
            isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
         let model := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T)
            hF (x := θ) hθne
         PerfectField B ∧ model.IsCurveOver B ∧
           IsProper (model ↘ Spec (.of B)) ∧
           SmoothOfRelativeDimension 1 (model ↘ Spec (.of B)) ∧
           GeometricallyIntegral (model ↘ Spec (.of B))) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hDc, _hF, _hfin, hPerf, _hcard, _hdata⟩ :=
    exists_functionFieldData_twistFixed (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hDc, ?_⟩
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
    IntermediateField.fixedField (Subgroup.zpowers Δ)
  let B : IntermediateField Fq T := algebraicClosure Fq T
  let θ : T := fixedFieldTheta (Fq := Fq) p (a * orderOf σ) K Δ
  have hθne : θ ≠ 0 := fixedFieldTheta_ne_zero (Fq := Fq) p (a * orderOf σ) K Δ
  have hθtr : Transcendental B θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p (a * orderOf σ) K Δ
  refine ⟨hθne, hθtr, ?_⟩
  let hF : TauCeti.IsFunctionField B T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
  let X := TauCeti.AlgebraicGeometry.twoChartModel (k := B) (F := T) hF (x := θ) hθne
  refine ⟨hPerf, ?_, ?_, ?_, ?_⟩
  · exact TauCeti.AlgebraicGeometry.twoChartModel.isCurveOver (hF := hF) (hx := hθne) hθtr
  · exact isProper_twoChartModel_functionField hF hθne
  · exact smoothOfRelativeDimension_one_twoChartModel hF hθne hθtr
  · exact geometricallyIntegral_of_exactConstants (hF := hF) (hx := hθne) hθtr
      (isIntegrallyClosedIn_algebraicClosure (k := Fq) (F := T))

end CarlitzAxSchanuel.Chebotarev

