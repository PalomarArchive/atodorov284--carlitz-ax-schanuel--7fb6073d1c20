module

public import CarlitzAxSchanuel.Chebotarev.TwistThetaCurveModel
public import CarlitzAxSchanuel.Chebotarev.ConstantBaseChange
public import CarlitzAxSchanuel.Chebotarev.FixedFieldConstants
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # G02a-2: the finite chart is `Spec O_T`

Part (a): for any function field `T / B` and parameter `x`, the finite chart ring
`holomorphyRing {P | x ∈ P.integers}` is the integral closure of `B[x]` in `T`.
Part (b): for the model with parameter `θ = fixedFieldTheta`, this identifies the finite
chart with `Spec O_T` where `O_T = integralClosure (Polynomial B) T` is the affine model
coordinate ring. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial AlgebraicGeometry

universe u

section GeneralChart

variable {B T : Type u} [Field B] [Field T] [Algebra B T]

/-- Part (a): the finite chart ring `𝒪_x` is the integral closure of `B[x]` in `T`. -/
noncomputable def finiteChartRingEquivIntegralClosure
    (hF : TauCeti.IsFunctionField B T) (x : T) :
    TauCeti.holomorphyRing {P : TauCeti.Place B T | x ∈ P.integers} ≃+*
      integralClosure (Algebra.adjoin B {x}) T where
  toFun a :=
    ⟨a.1, (TauCeti.mem_integralClosure_adjoin_iff hF).mpr
      (TauCeti.mem_holomorphyRing_iff.mp a.2)⟩
  invFun a :=
    ⟨a.1, TauCeti.mem_holomorphyRing_iff.mpr
      ((TauCeti.mem_integralClosure_adjoin_iff hF).mp a.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Part (a), scheme form: the finite chart of the two-chart model is the spectrum of the
integral closure of `B[x]` in `T`. -/
noncomputable def finiteChartSpecIsoIntegralClosure
    (hF : TauCeti.IsFunctionField B T) (x : T) :
    Spec (CommRingCat.of (TauCeti.holomorphyRing
        {P : TauCeti.Place B T | x ∈ P.integers})) ≅
      Spec (CommRingCat.of (integralClosure (Algebra.adjoin B {x}) T)) :=
  Scheme.Spec.mapIso (finiteChartRingEquivIntegralClosure hF x).toCommRingCatIso.symm.op

end GeneralChart

section ThetaChart

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Part (b): the finite chart of the two-chart model with parameter `θ` is isomorphic,
as a ring, to the affine model coordinate ring `O_T = integralClosure (Polynomial B) T`
where `B = twistFixedConstantsField` is the fixed constants field. -/
noncomputable def thetaFiniteChartRingEquivOT
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    TauCeti.holomorphyRing
        {P : TauCeti.Place
            (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
            (twistFixedField (Fq := Fq) p n K Δ) |
          fixedFieldTheta (Fq := Fq) p n K Δ ∈ P.integers} ≃+*
      integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) := by
  classical
  let L := twistCompositum (Fq := Fq) p n K
  let T : IntermediateField (RatFunc Fq) L := twistFixedField (Fq := Fq) p n K Δ
  let LA : IntermediateField Fq T := algebraicClosure Fq T
  let LK : IntermediateField Fq L := twistFixedConstantsField (Fq := Fq) p n K a
  letI : Algebra LK T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
  let θS : Algebra.adjoin LA {θ} := ⟨θ, Algebra.self_mem_adjoin_singleton LA θ⟩
  let hF : TauCeti.IsFunctionField LA T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hθtr : Transcendental LA θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  let fT : T →ₐ[Fq] L := (IntermediateField.val T).restrictScalars Fq
  let eMap : LA ≃ₐ[Fq] LA.map fT := IntermediateField.equivMap LA fT
  have hmap : LA.map fT = LK := by
    simpa [LA, LK, T, fT] using
      map_algebraicClosure_fixedField_eq (Fq := Fq) p n K a hdiv Δ hΔD
  let eB : LA ≃ₐ[Fq] LK :=
    { toFun := fun β => ⟨(eMap β : L), by
        rw [← hmap]
        exact (eMap β).2⟩
      invFun := fun γ => eMap.symm ⟨(γ : L), by
        rw [hmap]
        exact γ.2⟩
      left_inv := fun β => by
        change eMap.symm ⟨(eMap β : L), _⟩ = β
        simp
      right_inv := fun γ => by
        apply Subtype.ext
        change (eMap (eMap.symm ⟨(γ : L), _⟩) : L) = (γ : L)
        simp
      map_mul' := fun β β' => by
        apply Subtype.ext
        change (eMap (β * β') : L) = (eMap β : L) * (eMap β' : L)
        exact congrArg Subtype.val (map_mul eMap β β')
      map_add' := fun β β' => by
        apply Subtype.ext
        change (eMap (β + β') : L) = (eMap β : L) + (eMap β' : L)
        exact congrArg Subtype.val (map_add eMap β β')
      commutes' := fun c => by
        apply Subtype.ext
        change (eMap (algebraMap Fq LA c) : L) = algebraMap Fq L c
        rw [IntermediateField.coe_equivMap_apply]
        rfl }
  have heB_coe : ∀ β : LA, ((eB β : LK) : L) = ((β : T) : L) := by
    intro β
    change (eMap β : L) = ((β : T) : L)
    rw [IntermediateField.coe_equivMap_apply]
    rfl
  have hmap_eB : (algebraMap LK T).comp (eB.toRingEquiv : LA →+* LK) = algebraMap LA T := by
    apply RingHom.ext
    intro β
    apply Subtype.ext
    change ((eB β : LK) : L) = ((β : T) : L)
    exact heB_coe β
  let polyToAdj : Polynomial LA ≃ₐ[LA] Algebra.adjoin LA {θ} :=
    Polynomial.algEquivOfTranscendental LA θ hθtr
  let polyEquiv : Polynomial LA ≃+* Polynomial LK :=
    Polynomial.mapEquiv eB.toRingEquiv
  let eBase : Algebra.adjoin LA {θ} ≃+* Polynomial LK :=
    polyToAdj.symm.toRingEquiv.trans polyEquiv
  have hcompatBase : (algebraMap (Polynomial LK) T).comp eBase.toRingHom =
      algebraMap (Algebra.adjoin LA {θ}) T := by
    apply RingHom.ext
    intro s
    let p : Polynomial LA := polyToAdj.symm s
    have hs : polyToAdj p = s := polyToAdj.apply_symm_apply s
    rw [← hs]
    change Polynomial.eval₂ (algebraMap LK T) θ (eBase (polyToAdj p)) =
      ((polyToAdj p : Algebra.adjoin LA {θ}) : T)
    have he : eBase (polyToAdj p) = polyEquiv p := by
      change polyEquiv (polyToAdj.symm (polyToAdj p)) = polyEquiv p
      rw [polyToAdj.symm_apply_apply]
    have hval : ((polyToAdj p : Algebra.adjoin LA {θ}) : T) =
        Polynomial.eval₂ (algebraMap LA T) θ p := by
      change ((Polynomial.algEquivOfTranscendental LA θ hθtr p :
        Algebra.adjoin LA {θ}) : T) = Polynomial.eval₂ (algebraMap LA T) θ p
      rw [Polynomial.algEquivOfTranscendental_apply (R := LA) (s := θ) hθtr]
      change ((Polynomial.aeval θS p : Algebra.adjoin LA {θ}) : T) =
        Polynomial.eval₂ (algebraMap LA T) θ p
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
    rw [he, hval]
    simp only [polyEquiv, Polynomial.mapEquiv_apply]
    rw [Polynomial.eval₂_map, hmap_eB]
  have hcompatSym : (algebraMap (Algebra.adjoin LA {θ}) T).comp eBase.symm.toRingHom =
      algebraMap (Polynomial LK) T := by
    apply RingHom.ext
    intro b
    obtain ⟨s, rfl⟩ := eBase.surjective b
    change algebraMap (Algebra.adjoin LA {θ}) T (eBase.symm (eBase s)) =
      algebraMap (Polynomial LK) T (eBase s)
    rw [eBase.symm_apply_apply]
    have h := congrArg (fun φ : Algebra.adjoin LA {θ} →+* T => φ s) hcompatBase
    exact h.symm
  have hInt : ∀ x : T, IsIntegral (Algebra.adjoin LA {θ}) x ↔
      IsIntegral (Polynomial LK) x := by
    intro x
    constructor
    · rintro ⟨p, hp, hroot⟩
      refine ⟨p.map eBase.toRingHom, hp.map eBase.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map, hcompatBase]
      exact hroot
    · rintro ⟨p, hp, hroot⟩
      refine ⟨p.map eBase.symm.toRingHom, hp.map eBase.symm.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map, hcompatSym]
      exact hroot
  let eClosure : integralClosure (Algebra.adjoin LA {θ}) T ≃+*
      integralClosure (Polynomial LK) T :=
    { toFun := fun x => ⟨x.1, (hInt x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hInt x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (finiteChartRingEquivIntegralClosure hF θ).trans eClosure

/-- Part (b), scheme form: the finite chart `Spec 𝒪_θ` of the θ-model is isomorphic to
`Spec O_T`. -/
noncomputable def thetaFiniteChartSpecIsoOT
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    Spec (CommRingCat.of (TauCeti.holomorphyRing
        {P : TauCeti.Place
            (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
            (twistFixedField (Fq := Fq) p n K Δ) |
          fixedFieldTheta (Fq := Fq) p n K Δ ∈ P.integers})) ≅
      Spec (CommRingCat.of (integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ))) :=
  Scheme.Spec.mapIso
    (thetaFiniteChartRingEquivOT (Fq := Fq) p n K a hdiv Δ hΔD).toCommRingCatIso.symm.op

end ThetaChart

end CarlitzAxSchanuel.Chebotarev
