module

public import CarlitzAxSchanuel.Chebotarev.FiniteChartRationalPointEquiv
public import CarlitzAxSchanuel.Chebotarev.TwistFiniteChart

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1200000

/-! # Finite-chart rational points and `O_T`-homomorphisms for the twist model (G04a)

For the twist fixed field `T = L ^ <Δ>`, the constants `B = twistFixedConstantsField` and the
full constants `LA = algebraicClosure Fq T` of `T` are identified inside `L`. Combining the
finite-chart rational-point equivalence with the identification `Spec 𝒪_θ ≅ Spec O_T` maps
rational points on the finite affine chart to ring homomorphisms `O_T → F`. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

universe u

variable {Fq : Type u} [Field Fq] [Fintype Fq]

/-- The isomorphism between the fixed field `of Fq`-constants of `T` and the fixed constants
field realized in `L`. -/
noncomputable def twistFixedConstantsEquivAlgebraicClosure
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
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    LA ≃+* LK := by
  classical
  intro T LA LK
  let L := twistCompositum (Fq := Fq) p n K
  let fT : T →ₐ[Fq] L := (IntermediateField.val T).restrictScalars Fq
  let eMap : LA ≃ₐ[Fq] LA.map fT := IntermediateField.equivMap LA fT
  have hmap : LA.map fT = LK := by
    simpa [LA, LK, T, fT] using
      map_algebraicClosure_fixedField_eq (Fq := Fq) p n K a hdiv Δ hΔD
  exact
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
        exact congrArg Subtype.val (map_add eMap β β') }

/-- The identification above preserves the maps into `T`. -/
theorem algebraMap_twistFixedConstants_comp_equiv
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
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    (algebraMap LK T).comp (twistFixedConstantsEquivAlgebraicClosure
      (Fq := Fq) p n K a hdiv Δ hΔD).toRingHom = algebraMap LA T := by
  classical
  intro T LA LK
  let L := twistCompositum (Fq := Fq) p n K
  let fT : T →ₐ[Fq] L := (IntermediateField.val T).restrictScalars Fq
  let eMap : LA ≃ₐ[Fq] LA.map fT := IntermediateField.equivMap LA fT
  apply RingHom.ext
  intro β
  apply Subtype.ext
  change (twistFixedConstantsEquivAlgebraicClosure
      (Fq := Fq) p n K a hdiv Δ hΔD β : L) = ((β : T) : L)
  change (eMap β : L) = ((β : T) : L)
  rw [IntermediateField.coe_equivMap_apply]
  rfl


/-- The finite holomorphy ring at `θ` is the integral closure of `Polynomial LA` in `T`,
with the canonical polynomial algebra structure `X ↦ θ`. -/
noncomputable def twistFiniteChartRingEquivIntegralClosureLA
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
    letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
    finiteChartRing LA T θ ≃+* integralClosure (Polynomial LA) T := by
  classical
  intro T LA θ
  let hF : TauCeti.IsFunctionField LA T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hθtr : Transcendental LA θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
  have hcomp : (algebraMap (Algebra.adjoin LA {θ}) T).comp
      (Polynomial.algEquivOfTranscendental LA θ hθtr).toRingHom =
      algebraMap (Polynomial LA) T := by
    apply RingHom.ext
    intro p
    change ((Polynomial.algEquivOfTranscendental LA θ hθtr p :
        Algebra.adjoin LA {θ}) : T) =
      Polynomial.eval₂ (algebraMap LA T) θ p
    rw [Polynomial.algEquivOfTranscendental_apply (R := LA) (s := θ) hθtr]
    change ((Polynomial.aeval (⟨θ, Algebra.self_mem_adjoin_singleton LA θ⟩ :
      Algebra.adjoin LA {θ}) p : Algebra.adjoin LA {θ}) : T) = _
    rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
  exact holomorphyRingEquivIntegralClosurePolynomial hF hθtr hcomp

/-- The integral closure of `Polynomial LA` in `T` is ring-isomorphic to the integral closure
of `Polynomial LK` in `T`, where `LK` is the fixed constants field realized inside `L`. -/
noncomputable def twistIntegralClosureEquivConstants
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
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LK) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
    integralClosure (Polynomial LA) T ≃+* integralClosure (Polynomial LK) T := by
  classical
  intro T LA LK θ
  letI : Algebra LK T :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
  let eB : LA ≃+* LK :=
    twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
  have hmap : (algebraMap LK T).comp eB.toRingHom = algebraMap LA T :=
    algebraMap_twistFixedConstants_comp_equiv (Fq := Fq) p n K a hdiv Δ hΔD
  let ePoly : Polynomial LA ≃+* Polynomial LK := Polynomial.mapEquiv eB
  have hLK_apply (p : Polynomial LK) :
      algebraMap (Polynomial LK) T p =
        Polynomial.eval₂ (algebraMap LK T) θ p := by
    change (Polynomial.eval₂RingHom (algebraMap LK T)
      (algebraMap (RatFunc Fq) T RatFunc.X)) p = _
    rfl
  have hLA_apply (p : Polynomial LA) :
      algebraMap (Polynomial LA) T p =
        Polynomial.eval₂ (algebraMap LA T) θ p := by
    change (Polynomial.aeval θ) p = _
    rw [Polynomial.aeval_def]
  have hcomp : (algebraMap (Polynomial LK) T).comp ePoly.toRingHom =
      algebraMap (Polynomial LA) T := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change algebraMap (Polynomial LK) T (ePoly (Polynomial.C c)) =
        algebraMap (Polynomial LA) T (Polynomial.C c)
      rw [show ePoly (Polynomial.C c) = Polynomial.C (eB c) by
        simp [ePoly, Polynomial.mapEquiv_apply]]
      rw [hLK_apply, hLA_apply]
      simp only [Polynomial.eval₂_C]
      exact (congrArg (fun g : LA →+* T => g c) hmap)
    · change algebraMap (Polynomial LK) T (ePoly Polynomial.X) =
        algebraMap (Polynomial LA) T Polynomial.X
      rw [show ePoly Polynomial.X = Polynomial.X by
        simp [ePoly, Polynomial.mapEquiv_apply]]
      rw [hLK_apply, hLA_apply]
      simp
  exact integralClosureRingEquivOfRingEquiv (R := Polynomial LA)
    (S := Polynomial LK) (U := T) ePoly hcomp


/-- The finite chart ring at `θ` is ring-isomorphic to `O_T = integralClosure B[θ] T`. -/
noncomputable def twistFiniteChartRingEquivOT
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
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    let LA : IntermediateField Fq T := algebraicClosure Fq T
    let LK : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
      twistFixedConstantsField (Fq := Fq) p n K a
    let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
    letI : Algebra LK T :=
      twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LK) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
    finiteChartRing LA T θ ≃+* integralClosure (Polynomial LK) T := by
  classical
  intro T LA LK θ
  letI : Algebra LK T :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LK) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
  exact (twistFiniteChartRingEquivIntegralClosureLA (Fq := Fq) p n K Δ).trans
    (twistIntegralClosureEquivConstants (Fq := Fq) p n K a hdiv Δ hΔD)


/-- **G04a-1/G04a-2 (twist form).** Rational points on the finite affine chart of the θ-model
are in bijection with `B[θ]`-algebra homomorphisms `O_T →ₐ[B] F`, where `B` is the fixed
constants field `twistFixedConstantsField` and `F` is any field with a `B`-algebra structure
(the full-constants field `LA` is mapped to `B` via the canonical isomorphism inside `L`). -/
noncomputable def twistFiniteChartPointsEquivOTAlgHom
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (F : Type u) [Field F]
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
    finiteChartPoints (B := LA) (T := T) (L := F)
        (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
        (fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ) ≃
      (integralClosure (Polynomial LK) T →ₐ[LK] F) := by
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
  let U := finiteChartRing LA T θ
  let O := integralClosure (Polynomial LK) T
  let eTheta : U ≃+* O :=
    twistFiniteChartRingEquivOT (Fq := Fq) p n K a hdiv Δ hΔD
  have heTheta_coe : ∀ z : U, (eTheta z : T) = (z : T) := fun _ => rfl
  have hbase (β : LA) :
      eTheta (algebraMap LA U β) = algebraMap LK O (eB β) := by
    apply Subtype.ext
    rw [heTheta_coe]
    change (algebraMap LA T β) = algebraMap (Polynomial LK) T (Polynomial.C (eB β))
    have hC : (algebraMap (Polynomial LK) T) (Polynomial.C (eB β)) =
        algebraMap LK T (eB β) := by
      change (Polynomial.eval₂RingHom (algebraMap LK T)
        (algebraMap (RatFunc Fq) T RatFunc.X)) (Polynomial.C (eB β)) = _
      exact congrArg (fun g : LK →+* T => g (eB β))
        (Polynomial.eval₂RingHom_comp_C (algebraMap LK T)
          (algebraMap (RatFunc Fq) T RatFunc.X))
    rw [hC]
    exact (congrArg (fun g : LA →+* T => g β)
      (algebraMap_twistFixedConstants_comp_equiv (Fq := Fq) p n K a hdiv Δ hΔD)).symm
  let toOT : (U →ₐ[LA] F) → (O →ₐ[LK] F) := fun φ =>
    { toRingHom := φ.toRingHom.comp eTheta.symm.toRingHom
      commutes' := fun c => by
        have hc : eTheta.symm (algebraMap LK O c) =
            algebraMap LA U (eB.symm c) := by
          apply eTheta.injective
          rw [eTheta.apply_symm_apply, hbase (eB.symm c), eB.apply_symm_apply]
        change φ (eTheta.symm (algebraMap LK O c)) = algebraMap LK F c
        rw [hc, φ.commutes]
        change algebraMap LK F (eB (eB.symm c)) = algebraMap LK F c
        rw [eB.apply_symm_apply] }
  let fromOT : (O →ₐ[LK] F) → (U →ₐ[LA] F) := fun ψ =>
    { toRingHom := ψ.toRingHom.comp eTheta.toRingHom
      commutes' := fun β => by
        change ψ (eTheta (algebraMap LA U β)) = algebraMap LA F β
        rw [hbase β, ψ.commutes]
        rfl }
  have hleft : ∀ φ : U →ₐ[LA] F, fromOT (toOT φ) = φ := by
    intro φ
    apply AlgHom.ext
    intro z
    change φ (eTheta.symm (eTheta z)) = φ z
    rw [eTheta.symm_apply_apply]
  have hright : ∀ ψ : O →ₐ[LK] F, toOT (fromOT ψ) = ψ := by
    intro ψ
    apply AlgHom.ext
    intro z
    change ψ (eTheta (eTheta.symm z)) = ψ z
    rw [eTheta.apply_symm_apply]
  let homEquiv : (U →ₐ[LA] F) ≃ (O →ₐ[LK] F) :=
    { toFun := toOT
      invFun := fromOT
      left_inv := hleft
      right_inv := hright }
  exact (finiteChartPointsEquivAlgHom hF hxθ).trans homEquiv


/-- Cardinality form of `twistFiniteChartPointsEquivOTAlgHom`, suitable for finite-field
point counts. -/
theorem natCard_twistFiniteChartPoints_eq_OTAlgHom
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (F : Type u) [Field F]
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
    Nat.card (finiteChartPoints (B := LA) (T := T) (L := F)
        (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
        (fixedFieldTheta_ne_zero (Fq := Fq) p n K Δ)) =
      Nat.card (integralClosure (Polynomial LK) T →ₐ[LK] F) :=
  Nat.card_congr (twistFiniteChartPointsEquivOTAlgHom (Fq := Fq)
    p n K a hdiv Δ hΔD F)

end CarlitzAxSchanuel.Chebotarev
