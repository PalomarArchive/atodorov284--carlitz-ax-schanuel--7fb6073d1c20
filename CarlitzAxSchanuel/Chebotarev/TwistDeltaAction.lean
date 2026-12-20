module

public import CarlitzAxSchanuel.Chebotarev.TwistIntegralClosureExtension
public import CarlitzAxSchanuel.Chebotarev.TwistLift
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # The lifted automorphism action on `O_L = O_T ⊗_B D` (T04b-3a)

Let `Δ` be the compatible lift of `Frob_q^a` and `σ` on `L = K · D(θ)`. On the
integral closure `O_L = integralClosure D[θ] L`, `Δ` induces a `B`-algebra automorphism
(`twistDeltaIntegralClosureAlgEquiv`). On `O_T ⊗_B D`, the tensor factor map
`id ⊗ Frob_q^a` (`twistTensorFrobeniusAlgEquiv`) agrees with this action through the
product map `twistIntegralClosureProductMap`
(`twistIntegralClosureProductMap_tensorFrobenius`). -/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

lemma twistFrobeniusConstants_fixedConstants (a : ℕ)
    (b : twistFixedConstantsField (Fq := Fq) p n K a) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    twistFrobeniusConstants p n a
        (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
          (twistConstants (Fq := Fq) p n) b) =
      algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) b := by
  classical
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  let B := twistFixedConstantsField (Fq := Fq) p n K a
  let D := twistConstants (Fq := Fq) p n
  let x : D := algebraMap B D b
  have hx : x ∈ (twistFixedConstantsPreimage (Fq := Fq) p n a : Set D) := by
    change (twistFixedConstantsToTwist (Fq := Fq) p n K a b : D) ∈ _
    change ((twistFixedConstantsEquiv (Fq := Fq) p n K a).symm b :
      twistFixedConstantsPreimage (Fq := Fq) p n a).1 ∈ _
    exact ((twistFixedConstantsEquiv (Fq := Fq) p n K a).symm b).2
  have hx' := hx
  unfold twistFixedConstantsPreimage at hx'
  rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff] at hx'
  have hfix : ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq D) ^ a) x = x :=
    hx' _ (Subgroup.mem_zpowers _)
  change twistFrobeniusConstants p n a x = x
  unfold twistFrobeniusConstants
  exact hfix

noncomputable def twistFrobeniusFixedConstantsAlgEquiv (a : ℕ) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    twistConstants (Fq := Fq) p n ≃ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      twistConstants (Fq := Fq) p n := by
  classical
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  exact { twistFrobeniusConstants p n a with
    commutes' := fun b => twistFrobeniusConstants_fixedConstants (Fq := Fq) p n K a b }

lemma algEquiv_polynomial_action_of
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (f : twistConstants (Fq := Fq) p n ≃ₐ[Fq] twistConstants (Fq := Fq) p n)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K (f d)) :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    ∀ q : Polynomial (twistConstants (Fq := Fq) p n),
      Δ (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K) q) =
        algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)
          (Polynomial.mapEquiv f.toRingEquiv q) := by
  classical
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  intro q
  let f' : Polynomial (twistConstants (Fq := Fq) p n) →+* twistCompositum (Fq := Fq) p n K :=
    Δ.toRingHom.comp (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K))
  let g' : Polynomial (twistConstants (Fq := Fq) p n) →+* twistCompositum (Fq := Fq) p n K :=
    (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K)).comp
      (Polynomial.mapEquiv f.toRingEquiv).toRingHom
  have hDL : algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) =
      Polynomial.eval₂RingHom
        (algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K))
        (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X) := rfl
  have hfg : f' = g' := by
    apply Polynomial.ringHom_ext
    · intro d
      dsimp [f', g']
      rw [hDL]
      simp only [Polynomial.mapEquiv_apply, Polynomial.map_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact hΔD d
    · dsimp [f', g']
      rw [hDL]
      simp only [Polynomial.mapEquiv_apply, Polynomial.map_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact Δ.commutes RatFunc.X
  exact congrArg (fun h => h q) hfg

noncomputable def twistDeltaOnIntegralClosureOf
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (f : twistConstants (Fq := Fq) p n ≃ₐ[Fq] twistConstants (Fq := Fq) p n)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K (f d)) :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) →+*
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) := by
  classical
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  have hcomp : (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)).comp
        (Polynomial.mapEquiv f.toRingEquiv).toRingHom =
      Δ.toRingHom.comp (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)) := by
    refine RingHom.ext fun q => ?_
    exact (algEquiv_polynomial_action_of (Fq := Fq) p n K Δ f hΔD q).symm
  exact
    { toFun := fun y =>
        ⟨Δ y.1, IsIntegral.map_of_comp_eq
          (Polynomial.mapEquiv f.toRingEquiv).toRingHom Δ.toRingHom hcomp y.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun x y => by apply Subtype.ext; simp }

lemma twistDeltaOnIntegralClosureOf_apply
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (f : twistConstants (Fq := Fq) p n ≃ₐ[Fq] twistConstants (Fq := Fq) p n)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K (f d)) :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    ∀ y : integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K),
      ((twistDeltaOnIntegralClosureOf (Fq := Fq) p n K Δ f hΔD y :
        integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :
          twistCompositum (Fq := Fq) p n K) = Δ y.1 := by
  intro y
  rfl

lemma algEquiv_inv_action (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    ∀ d : twistConstants (Fq := Fq) p n,
      Δ.symm (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          ((twistFrobeniusConstants p n a).symm d) := by
  intro d
  apply Δ.injective
  rw [AlgEquiv.apply_symm_apply, hΔD]
  change twistConstantsToCompositum (Fq := Fq) p n K d =
    twistConstantsToCompositum (Fq := Fq) p n K
      ((twistFrobeniusConstants p n a) ((twistFrobeniusConstants p n a).symm d))
  rw [AlgEquiv.apply_symm_apply]

noncomputable def twistDeltaIntegralClosureEquiv (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) ≃+*
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) := by
  classical
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  let f : twistConstants (Fq := Fq) p n ≃ₐ[Fq] twistConstants (Fq := Fq) p n :=
    twistFrobeniusConstants p n a
  let φ : integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) →+*
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
    twistDeltaOnIntegralClosureOf (Fq := Fq) p n K Δ f hΔD
  have hΔD_inv : ∀ d : twistConstants (Fq := Fq) p n,
      Δ.symm (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K (f.symm d) :=
    algEquiv_inv_action (Fq := Fq) p n K a Δ hΔD
  let φinv : integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) →+*
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
    twistDeltaOnIntegralClosureOf (Fq := Fq) p n K Δ.symm f.symm hΔD_inv
  have hleft : φinv.comp φ = RingHom.id _ := by
    refine RingHom.ext fun y => ?_
    apply Subtype.ext
    change Δ.symm (Δ y.1) = y.1
    simp
  have hright : φ.comp φinv = RingHom.id _ := by
    refine RingHom.ext fun y => ?_
    apply Subtype.ext
    change Δ (Δ.symm y.1) = y.1
    simp
  have hinj : Function.Injective φ := by
    intro x y h
    have h' := congrArg φinv h
    simpa [← RingHom.comp_apply, hleft] using h'
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨φinv y, ?_⟩
    exact RingHom.congr_fun hright y
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

noncomputable def twistDeltaIntegralClosureAlgEquiv (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    letI : IsScalarTower (twistConstants (Fq := Fq) p n)
        (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :=
      Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K))
    integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) ≃ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) := by
  classical
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower (twistConstants (Fq := Fq) p n)
      (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)) :=
    Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n)
      (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K))
  exact { twistDeltaIntegralClosureEquiv (Fq := Fq) p n K a Δ hΔD with
    commutes' := fun b => by
      apply Subtype.ext
      change Δ ((algebraMap (twistConstants (Fq := Fq) p n)
          (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
            (twistCompositum (Fq := Fq) p n K))
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n) b) :
              twistCompositum (Fq := Fq) p n K)) =
        (algebraMap (twistConstants (Fq := Fq) p n)
          (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
            (twistCompositum (Fq := Fq) p n K))
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n) b) :
              twistCompositum (Fq := Fq) p n K)
      change Δ (twistConstantsToCompositum (Fq := Fq) p n K
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n) b)) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n) b)
      rw [hΔD]
      change twistConstantsToCompositum (Fq := Fq) p n K
          (twistFrobeniusConstants p n a
            (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
              (twistConstants (Fq := Fq) p n) b)) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n) b)
      rw [twistFrobeniusConstants_fixedConstants] }

noncomputable def twistTensorFrobeniusAlgEquiv (a : ℕ)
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
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :=
      Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K))
    letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    (integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ)) ⊗[twistFixedConstantsField (Fq := Fq) p n K a]
        (twistConstants (Fq := Fq) p n) ≃ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      (integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ)) ⊗[twistFixedConstantsField (Fq := Fq) p n K a]
        (twistConstants (Fq := Fq) p n) := by
  classical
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
  exact Algebra.TensorProduct.congr (AlgEquiv.refl) (twistFrobeniusFixedConstantsAlgEquiv (Fq := Fq) p n K a)

lemma twistTensorFrobeniusAlgEquiv_tmul (a : ℕ)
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
    ∀ (x : integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ))
      (d : twistConstants (Fq := Fq) p n),
      twistTensorFrobeniusAlgEquiv (Fq := Fq) p n K a Δ hΔD (x ⊗ₜ d) =
        x ⊗ₜ twistFrobeniusConstants p n a d := by
  classical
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
  intro x d
  unfold twistTensorFrobeniusAlgEquiv
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

set_option maxHeartbeats 2000000 in
/-- **T04b-3a.** The product map intertwines `id ⊗ Frob_q^a` on `O_T ⊗_B D` with the
lifted automorphism on `O_L`. -/
theorem twistIntegralClosureProductMap_tensorFrobenius (a : ℕ)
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
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :=
      Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K))
    letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n)
        (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
          (twistCompositum (Fq := Fq) p n K)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD).comp
        (twistTensorFrobeniusAlgEquiv (Fq := Fq) p n K a Δ hΔD).toAlgHom =
      (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD).toAlgHom.comp
        (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD) := by
  classical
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
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)) :=
    Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n)
      (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K))
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n)
      (integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hcomp := twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD
  have hfixmap : ∀ x : integralClosure
      (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ),
      twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD
        (integralClosureMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
          (D := twistConstants (Fq := Fq) p n)
          (T := twistFixedField (Fq := Fq) p n K Δ)
          (L := twistCompositum (Fq := Fq) p n K) hcomp x) =
        integralClosureMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
          (D := twistConstants (Fq := Fq) p n)
          (T := twistFixedField (Fq := Fq) p n K Δ)
          (L := twistCompositum (Fq := Fq) p n K) hcomp x := by
    intro x
    apply Subtype.ext
    change Δ ((x.1 : twistCompositum (Fq := Fq) p n K)) =
      (x.1 : twistCompositum (Fq := Fq) p n K)
    have hmem : (x.1 : twistCompositum (Fq := Fq) p n K) ∈
        IntermediateField.fixedField (Subgroup.zpowers Δ) := x.1.2
    rw [IntermediateField.mem_fixedField_iff] at hmem
    exact hmem Δ (Subgroup.mem_zpowers Δ)
  have hconst : ∀ d : twistConstants (Fq := Fq) p n,
      twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD
        (integralClosureConstMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
          (D := twistConstants (Fq := Fq) p n)
          (L := twistCompositum (Fq := Fq) p n K) d) =
        integralClosureConstMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
          (D := twistConstants (Fq := Fq) p n)
          (L := twistCompositum (Fq := Fq) p n K)
          (twistFrobeniusConstants p n a d) := by
    intro d
    apply Subtype.ext
    change Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
      twistConstantsToCompositum (Fq := Fq) p n K (twistFrobeniusConstants p n a d)
    exact hΔD d
  let F : (integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ)) ⊗[twistFixedConstantsField (Fq := Fq) p n K a]
        (twistConstants (Fq := Fq) p n) →ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
    (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD).comp
      (twistTensorFrobeniusAlgEquiv (Fq := Fq) p n K a Δ hΔD).toAlgHom
  let G : (integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ)) ⊗[twistFixedConstantsField (Fq := Fq) p n K a]
        (twistConstants (Fq := Fq) p n) →ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
    (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD).toAlgHom.comp
      (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD)
  change F = G
  have hlin : F.toLinearMap = G.toLinearMap := by
    apply TensorProduct.ext'
    intro x d
    change twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
        (twistTensorFrobeniusAlgEquiv (Fq := Fq) p n K a Δ hΔD (x ⊗ₜ d)) =
      twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD
        (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD (x ⊗ₜ d))
    rw [twistTensorFrobeniusAlgEquiv_tmul (Fq := Fq) p n K a Δ hΔD x d]
    rw [twistIntegralClosureProductMap_tmul (Fq := Fq) p n K a Δ hΔD x (twistFrobeniusConstants p n a d)]
    rw [twistIntegralClosureProductMap_tmul (Fq := Fq) p n K a Δ hΔD x d]
    rw [map_mul, hfixmap x, hconst d]
  exact AlgHom.ext fun z => congrArg (fun L => L z) hlin

end CarlitzAxSchanuel.Chebotarev




