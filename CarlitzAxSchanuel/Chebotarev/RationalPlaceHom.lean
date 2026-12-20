module

public import CarlitzAxSchanuel.Chebotarev.TwistFrobeniusCount

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti Polynomial IntermediateField

/-- A rational place of a finite constant extension at which the model parameter is integral
produces a `B`-algebra homomorphism from the integral closure `O_T` to the finite residue
field. -/
theorem exists_algHom_integralClosure_of_rationalPlace
    {B T F F' : Type*} [Field B] [Field T] [Field F] [Field F']
    [Algebra B T] [Algebra B F]
    [Algebra (Polynomial B) T] [IsScalarTower B (Polynomial B) T]
    [Algebra F F'] [Algebra T F'] [Algebra B F']
    [IsScalarTower B F F'] [IsScalarTower B T F']
    (θ : T) (hθX : algebraMap (Polynomial B) T Polynomial.X = θ)
    (P' : TauCeti.Place F F') (hdeg : P'.degree = 1)
    (hθint : algebraMap T F' θ ∈ P'.integers)
    [Algebra B (integralClosure (Polynomial B) T)]
    [IsScalarTower B (Polynomial B) (integralClosure (Polynomial B) T)] :
    ∃ φ : integralClosure (Polynomial B) T →ₐ[B] F,
      φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X) =
        (TauCeti.Place.residueFieldEquivOfDegreeEqOne P' hdeg).symm
          (IsLocalRing.residue P'.integers ⟨algebraMap T F' θ, hθint⟩) := by
  classical
  let θ' : F' := algebraMap T F' θ
  let ev : Polynomial B →+* F' :=
    Polynomial.eval₂RingHom (algebraMap B F') θ'
  have hTpoly : (algebraMap (Polynomial B) T : Polynomial B →+* T) = (Polynomial.aeval θ).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change algebraMap (Polynomial B) T (Polynomial.C a) =
        (Polynomial.aeval θ) (Polynomial.C a)
      rw [Polynomial.aeval_C, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply B (Polynomial B) T a]
    · simpa using hθX
  have hcompat : ∀ p : Polynomial B,
      algebraMap T F' (algebraMap (Polynomial B) T p) = ev p := by
    intro p
    rw [hTpoly]
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom B T F') θ p
    have h' : Polynomial.aeval θ' p = algebraMap T F' (Polynomial.aeval θ p) := by
      simpa [θ'] using h
    change algebraMap T F' (Polynomial.aeval θ p) = ev p
    rw [← h']
    rfl
  letI : Algebra (Polynomial B) F' := ev.toAlgebra
  haveI : IsScalarTower (Polynomial B) T F' :=
    IsScalarTower.of_algebraMap_eq fun p => (hcompat p).symm
  haveI : IsScalarTower B (Polynomial B) F' :=
    IsScalarTower.of_algebraMap_eq fun b => by
      change algebraMap B F' b = Polynomial.eval₂ (algebraMap B F') θ' (Polynomial.C b)
      rw [Polynomial.eval₂_C]
  have hcoeff : ∀ b : B, algebraMap B F' b ∈ P'.integers := by
    intro b
    rw [IsScalarTower.algebraMap_apply B F F' b]
    exact P'.algebraMap_mem_integers (algebraMap B F b)
  have hR : ∀ r : Polynomial B, ev r ∈ P'.integers := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
    | monomial n b =>
        change Polynomial.eval₂ (algebraMap B F') θ' (Polynomial.monomial n b) ∈ P'.integers
        rw [Polynomial.eval₂_monomial]
        exact mul_mem (hcoeff b) (pow_mem hθint n)
  have himage : ∀ x : integralClosure (Polynomial B) T,
      algebraMap T F' (x : T) ∈ P'.integers := by
    intro x
    have hxint : IsIntegral (Polynomial B) (x : T) := x.2
    have hxmap : IsIntegral (Polynomial B) (algebraMap T F' (x : T)) :=
      IsIntegral.map (IsScalarTower.toAlgHom (Polynomial B) T F') hxint
    exact P'.mem_integers_of_isIntegral (R := Polynomial B) hR hxmap
  let toInt : integralClosure (Polynomial B) T →+* P'.integers :=
    RingHom.codRestrict
      ((algebraMap T F').comp (integralClosure (Polynomial B) T).val.toRingHom)
      P'.integers himage
  let e : P'.ResidueField →+* F :=
    (TauCeti.Place.residueFieldEquivOfDegreeEqOne P' hdeg).symm.toRingHom
  let φring : integralClosure (Polynomial B) T →+* F :=
    e.comp ((IsLocalRing.residue P'.integers).comp toInt)
  have hB : ∀ r : B, φring (algebraMap B (integralClosure (Polynomial B) T) r) =
      algebraMap B F r := by
    intro r
    have h1 : algebraMap B (integralClosure (Polynomial B) T) r =
        algebraMap (Polynomial B) (integralClosure (Polynomial B) T) (Polynomial.C r) := by
      rw [Polynomial.C_eq_algebraMap r]
      exact IsScalarTower.algebraMap_apply B (Polynomial B)
        (integralClosure (Polynomial B) T) r
    change e (IsLocalRing.residue P'.integers (toInt _)) = algebraMap B F r
    rw [h1]
    have h2 : algebraMap T F'
        (((algebraMap (Polynomial B) (integralClosure (Polynomial B) T) (Polynomial.C r) :
          integralClosure (Polynomial B) T) : T)) =
        algebraMap F F' (algebraMap B F r) := by
      rw [Subalgebra.coe_algebraMap, Polynomial.C_eq_algebraMap r,
        ← IsScalarTower.algebraMap_apply B (Polynomial B) T r,
        ← IsScalarTower.algebraMap_apply B T F' r,
        ← IsScalarTower.algebraMap_apply B F F' r]
    have hintEq : toInt (algebraMap (Polynomial B)
          (integralClosure (Polynomial B) T) (Polynomial.C r)) =
        algebraMap F P'.integers (algebraMap B F r) := by
      apply Subtype.ext
      change algebraMap T F'
        (((algebraMap (Polynomial B) (integralClosure (Polynomial B) T)
          (Polynomial.C r) : integralClosure (Polynomial B) T) : T)) = _
      rw [h2, TauCeti.Place.coe_algebraMap_constants P' (algebraMap B F r)]
    have hres : IsLocalRing.residue P'.integers (toInt (algebraMap (Polynomial B)
          (integralClosure (Polynomial B) T) (Polynomial.C r))) =
        algebraMap F P'.ResidueField (algebraMap B F r) := by
      rw [hintEq]
      exact (TauCeti.Place.algebraMap_residueField (P := P')
        (R := F) (algebraMap B F r)).symm
    change e (IsLocalRing.residue P'.integers (toInt (algebraMap (Polynomial B)
      (integralClosure (Polynomial B) T) (Polynomial.C r)))) = algebraMap B F r
    rw [hres]
    let eAlg := TauCeti.Place.residueFieldEquivOfDegreeEqOne P' hdeg
    change eAlg.symm (algebraMap F P'.ResidueField (algebraMap B F r)) = algebraMap B F r
    rw [← TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply P' hdeg (algebraMap B F r)]
    exact eAlg.symm_apply_apply (algebraMap B F r)
  refine ⟨{ toRingHom := φring, commutes' := hB }, ?_⟩
  change e (IsLocalRing.residue P'.integers (toInt (algebraMap (Polynomial B)
    (integralClosure (Polynomial B) T) Polynomial.X))) = _
  have hX : toInt (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X) =
      ⟨algebraMap T F' θ, hθint⟩ := by
    apply Subtype.ext
    change algebraMap T F' ((algebraMap (Polynomial B) T Polynomial.X)) = algebraMap T F' θ
    rw [hθX]
  rw [hX]
  rfl

end CarlitzAxSchanuel.Chebotarev

namespace CarlitzAxSchanuel.Chebotarev

universe u

/-- Specialization of the rational-place hom bridge to the twist fixed field `T` and the
fixed constants `LK = twistFixedConstantsField`. -/
theorem twist_exists_OT_algHom_of_place
    {Fq : Type u} [Field Fq] [Fintype Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra (Polynomial Fq) K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower (Polynomial Fq) (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (F' : IntermediateField (twistFixedField (Fq := Fq) p n K Δ)
      (AlgebraicClosure (twistFixedField (Fq := Fq) p n K Δ)))
    (k' : IntermediateField (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) F')
    [FiniteDimensional (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) k']
    (P' : TauCeti.Place k' F') (hdeg : P'.degree = 1)
    (hθint : algebraMap (twistFixedField (Fq := Fq) p n K Δ) F'
      (fixedFieldTheta (Fq := Fq) p n K Δ) ∈ P'.integers) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    let eB : algebraicClosure Fq T ≃+* LK :=
      twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LK) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra LK k' :=
      ((algebraMap (algebraicClosure Fq T) k').comp eB.symm.toRingHom).toAlgebra
    letI : Algebra LK (integralClosure (Polynomial LK) T) :=
      Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
    ∃ φ : integralClosure (Polynomial LK) T →ₐ[LK] k',
      φ (algebraMap (Polynomial LK) (integralClosure (Polynomial LK) T) Polynomial.X) =
        (TauCeti.Place.residueFieldEquivOfDegreeEqOne P' hdeg).symm
          (IsLocalRing.residue P'.integers
            ⟨algebraMap T F' (fixedFieldTheta (Fq := Fq) p n K Δ), hθint⟩) := by
  classical
  intro T LK eB
  letI : Algebra LK T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra LK k' :=
    ((algebraMap (algebraicClosure Fq T) k').comp eB.symm.toRingHom).toAlgebra
  have hLT := algebraMap_twistFixedConstants_comp_equiv (Fq := Fq) p n K a hdiv Δ hΔD
  letI : Algebra LK F' :=
    ((algebraMap T F').comp (algebraMap LK T)).toAlgebra
  letI : Algebra LK (integralClosure (Polynomial LK) T) :=
    Algebra.restrictScalars LK (Polynomial LK) (integralClosure (Polynomial LK) T)
  haveI hSTpT : IsScalarTower LK T F' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change (algebraMap T F') (algebraMap LK T x) =
        (algebraMap T F') (algebraMap LK T x)
      rfl
  haveI hSTOT : IsScalarTower LK (Polynomial LK) (integralClosure (Polynomial LK) T) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hSTk'F' : IsScalarTower LK k' F' := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap T F' (algebraMap LK T c) =
      algebraMap k' F' (algebraMap (algebraicClosure Fq T) k' (eB.symm c))
    have hc : algebraMap LK T c = algebraMap (algebraicClosure Fq T) T (eB.symm c) := by
      have h := congrArg (fun f : algebraicClosure Fq T →+* T => f (eB.symm c)) hLT
      simpa [eB, RingHom.comp_apply] using h
    rw [hc,
      ← IsScalarTower.algebraMap_apply (algebraicClosure Fq T) T F' (eB.symm c),
      ← IsScalarTower.algebraMap_apply (algebraicClosure Fq T) k' F' (eB.symm c)]
  have hpolyST : IsScalarTower LK (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  have hθX : algebraMap (Polynomial LK) T Polynomial.X =
      fixedFieldTheta (Fq := Fq) p n K Δ := by
    apply Subtype.ext
    change Polynomial.eval₂ (algebraMap LK T) (algebraMap (RatFunc Fq) T RatFunc.X)
      Polynomial.X = algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X
    simp
  exact exists_algHom_integralClosure_of_rationalPlace
    (B := LK) (T := T) (F := k') (F' := F')
    (θ := fixedFieldTheta (Fq := Fq) p n K Δ) hθX P' hdeg hθint

end CarlitzAxSchanuel.Chebotarev
