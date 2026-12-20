module

public import CarlitzAxSchanuel.Chebotarev.FixedFieldCompositum
public import CarlitzAxSchanuel.Chebotarev.FixedFieldThetaDegree
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
public import CarlitzAxSchanuel.Chebotarev.TraceDual

@[expose] public section

/-! # Constant base change of integral closures (T04b-1a)

Given fields `B ⊆ T`, `B ⊆ D`, `T, D ⊆ L` with `L = T · D`, and compatible polynomial
algebra structures `B[X] → T` and `D[X] → L` sending `X` to the same element of `L`, there
is a canonical product `B`-algebra map
`O_T ⊗_B D → O_L`
on integral closures `O_T = integralClosure B[X] T` and `O_L = integralClosure D[X] L`.
The general construction is then specialized to the twist compositum and its fixed field.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 200000

open Polynomial
open scoped TensorProduct

namespace CarlitzAxSchanuel.Chebotarev

section FieldTensorProduct

variable {B D T L : Type*} [Field B] [Field D] [Field T] [Field L]
  [Algebra B D] [Algebra B T] [Algebra B L] [Algebra D L] [Algebra T L]
  [IsScalarTower B D L] [IsScalarTower B T L]

/-- The natural field-level map `T ⊗_B D → L` given by multiplication. -/
noncomputable def fieldTensorProductMap : T ⊗[B] D →ₐ[T] L :=
  Algebra.TensorProduct.lift (R := B) (S := T)
    (IsScalarTower.toAlgHom T T L) (IsScalarTower.toAlgHom B D L)
    (fun x y => Commute.all (algebraMap T L x) (algebraMap D L y))

@[simp]
theorem fieldTensorProductMap_tmul (t : T) (d : D) :
    fieldTensorProductMap (B := B) (D := D) (T := T) (L := L) (t ⊗ₜ[B] d) =
      algebraMap T L t * algebraMap D L d := rfl

end FieldTensorProduct

section GeneralIntegralClosure

variable {B D T L : Type*} [Field B] [Field D] [Field T] [Field L]
  [Algebra B D] [Algebra B T] [Algebra B L] [Algebra D L] [Algebra T L]
  [IsScalarTower B D L] [IsScalarTower B T L]
  [Algebra B[X] T] [IsScalarTower B B[X] T]
  [Algebra D[X] L] [IsScalarTower D D[X] L]

/-- The ring hom on integral closures induced by `T → L` and the coefficient map
`B[X] → D[X]`. -/
noncomputable def integralClosureMap
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T)) :
    integralClosure B[X] T →+* integralClosure D[X] L where
  toFun x := ⟨algebraMap T L x.1,
    IsIntegral.map_of_comp_eq (Polynomial.mapRingHom (algebraMap B D))
      (algebraMap T L) hcomp x.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := fun x y => by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' := fun x y => by apply Subtype.ext; simp

@[simp]
theorem integralClosureMap_coe
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T))
    (x : integralClosure B[X] T) :
    (integralClosureMap hcomp x : L) = algebraMap T L x.1 := rfl

/-- The `B`-algebra version of `integralClosureMap`. -/
noncomputable def integralClosureMapAlg
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)]
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T)) :
    integralClosure B[X] T →ₐ[B] integralClosure D[X] L where
  toRingHom := integralClosureMap hcomp
  commutes' := fun b => by
    apply Subtype.ext
    change algebraMap T L ((algebraMap B (integralClosure B[X] T) b).1) =
      ((algebraMap B (integralClosure D[X] L) b) : L)
    rw [IsScalarTower.algebraMap_apply B D (integralClosure D[X] L)]
    rw [Subalgebra.coe_algebraMap (integralClosure (Polynomial D) L) (algebraMap B D b)]
    rw [← IsScalarTower.algebraMap_apply B D L]
    rw [Subalgebra.coe_algebraMap (integralClosure (Polynomial B) T) b]
    rw [← IsScalarTower.algebraMap_apply B T L]

/-- The `B`-algebra map `D → O_L` induced by the constants. -/
noncomputable def integralClosureConstMap
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)] :
    D →ₐ[B] integralClosure D[X] L :=
  IsScalarTower.toAlgHom B D (integralClosure D[X] L)

/-- The product `B`-algebra map `O_T ⊗_B D → O_L`. -/
noncomputable def integralClosureTensorProductMap
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)]
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T)) :
    (integralClosure B[X] T) ⊗[B] D →ₐ[B] integralClosure D[X] L :=
  Algebra.TensorProduct.lift (R := B) (S := B)
    (integralClosureMapAlg hcomp) (integralClosureConstMap)
    (fun x y => Commute.all (integralClosureMapAlg hcomp x) (integralClosureConstMap y))

@[simp]
theorem integralClosureTensorProductMap_tmul
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)]
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T))
    (x : integralClosure B[X] T) (d : D) :
    integralClosureTensorProductMap hcomp (x ⊗ₜ[B] d) =
      integralClosureMapAlg (B := B) (D := D) (T := T) (L := L) hcomp x *
        integralClosureConstMap (B := B) (D := D) (L := L) d := rfl

@[simp]
theorem integralClosureMapAlg_coe
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)]
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T))
    (x : integralClosure B[X] T) :
    ((integralClosureMapAlg (B := B) (D := D) (T := T) (L := L) hcomp x :
        integralClosure D[X] L) : L) =
      algebraMap T L x.1 :=
  integralClosureMap_coe (B := B) (D := D) (T := T) (L := L) hcomp x

@[simp]
theorem integralClosureConstMap_coe
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)] (d : D) :
    ((integralClosureConstMap (B := B) (D := D) (L := L) d :
        integralClosure D[X] L) : L) =
      algebraMap D L d :=
  Subalgebra.coe_algebraMap (integralClosure D[X] L) d

/-- If the natural field-level tensor map is injective, then the integral-closure product map is
injective. -/
theorem integralClosureTensorProductMap_injective
    [Algebra B (integralClosure D[X] L)]
    [IsScalarTower B D (integralClosure D[X] L)]
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T))
    (hfield : Function.Injective
      (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L))) :
    Function.Injective
      (integralClosureTensorProductMap (B := B) (D := D) (T := T) (L := L) hcomp) := by
  let O_T := integralClosure B[X] T
  let O_L := integralClosure D[X] L
  let j : O_T →ₗ[B] T := (Subalgebra.val O_T).toLinearMap.restrictScalars B
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    simpa [j] using hxy
  have hTens_inj : Function.Injective (LinearMap.rTensor D j) := by
    haveI : Module.Flat B D := inferInstance
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := D) j hj
  have hcompat : ∀ u : O_T ⊗[B] D,
      ((integralClosureTensorProductMap (B := B) (D := D) (T := T) (L := L) hcomp u :
          O_L) : L) =
        fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
          (LinearMap.rTensor D j u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x d =>
      rw [integralClosureTensorProductMap_tmul]
      simp [j, fieldTensorProductMap_tmul]
    | add x y hx hy => simp [hx, hy]
  intro u v huv
  apply hTens_inj
  apply hfield
  rw [← hcompat u, ← hcompat v, congrArg Subtype.val huv]

end GeneralIntegralClosure



section TwistSpecialization

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

/-- The preimage in `D` of the fixed constants of the fixed field `T`. -/
noncomputable abbrev twistFixedConstantsPreimage (a : ℕ) :
    IntermediateField Fq (twistConstants (Fq := Fq) p n) :=
  IntermediateField.fixedField (Subgroup.zpowers
    ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
      (twistConstants (Fq := Fq) p n)) ^ a))

/-- The fixed constants `B` inside `L` are isomorphic to the fixed field of `Frob^a` in `D`. -/
noncomputable def twistFixedConstantsEquiv (a : ℕ) :
    twistFixedConstantsPreimage (Fq := Fq) p n a ≃ₐ[Fq]
      twistFixedConstantsField (Fq := Fq) p n K a :=
  IntermediateField.equivMap (twistFixedConstantsPreimage (Fq := Fq) p n a)
    (twistConstantsToCompositumAlgHom (Fq := Fq) p n K)

@[simp]
theorem coe_twistFixedConstantsEquiv (a : ℕ)
    (x : twistFixedConstantsPreimage (Fq := Fq) p n a) :
    ((twistFixedConstantsEquiv (Fq := Fq) p n K a x : twistFixedConstantsField
        (Fq := Fq) p n K a) : twistCompositum (Fq := Fq) p n K) =
      twistConstantsToCompositumAlgHom (Fq := Fq) p n K x.1 :=
  rfl

/-- The inclusion of the fixed constants `B` into `D`. -/
noncomputable def twistFixedConstantsToTwist (a : ℕ) :
    twistFixedConstantsField (Fq := Fq) p n K a →ₐ[Fq]
      twistConstants (Fq := Fq) p n :=
  (IntermediateField.val (twistFixedConstantsPreimage (Fq := Fq) p n a)).comp
    (twistFixedConstantsEquiv (Fq := Fq) p n K a).symm.toAlgHom

theorem twistConstantsToCompositumAlgHom_fixedConstantsToTwist (a : ℕ)
    (b : twistFixedConstantsField (Fq := Fq) p n K a) :
    twistConstantsToCompositumAlgHom (Fq := Fq) p n K
        (twistFixedConstantsToTwist (Fq := Fq) p n K a b) =
      (b : twistCompositum (Fq := Fq) p n K) := by
  change ((twistFixedConstantsEquiv (Fq := Fq) p n K a)
      ((twistFixedConstantsEquiv (Fq := Fq) p n K a).symm b) :
        twistCompositum (Fq := Fq) p n K) = (b : twistCompositum (Fq := Fq) p n K)
  rw [AlgEquiv.apply_symm_apply]

/-- The `B`-algebra structure on `D` via the fixed constants inclusion. -/
noncomputable def twistFixedConstantsAlgebraTwist (a : ℕ) :
    Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
  (twistFixedConstantsToTwist (Fq := Fq) p n K a).toRingHom.toAlgebra

theorem twistFixedConstants_isScalarTower_twist (a : ℕ) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) := by
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  apply IsScalarTower.of_algebraMap_eq
  intro b
  change (b : twistCompositum (Fq := Fq) p n K) =
    twistConstantsToCompositum (Fq := Fq) p n K
      (twistFixedConstantsToTwist (Fq := Fq) p n K a b)
  exact (twistConstantsToCompositumAlgHom_fixedConstantsToTwist
    (Fq := Fq) p n K a b).symm

/-- The fixed field `T = L ^ <Δ>` of the twist automorphism. -/
noncomputable abbrev twistFixedField
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
  IntermediateField.fixedField (Subgroup.zpowers Δ)


theorem twistFixedConstants_isScalarTower_fq_twist (a : ℕ) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    IsScalarTower Fq (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) := by
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap Fq (twistConstants (Fq := Fq) p n) c =
    twistFixedConstantsToTwist (Fq := Fq) p n K a
      (algebraMap Fq (twistFixedConstantsField (Fq := Fq) p n K a) c)
  exact ((twistFixedConstantsToTwist (Fq := Fq) p n K a).commutes c).symm

theorem finrank_twistConstants_over_fixedConstants (a : ℕ) (hdvd : a ∣ n) :
    letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) :=
      twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    Module.finrank (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) = n / a := by
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : IsScalarTower Fq (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) :=
    twistFixedConstants_isScalarTower_fq_twist (Fq := Fq) p n K a
  have ha : 0 < a :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmul : Module.finrank Fq (twistFixedConstantsField (Fq := Fq) p n K a) *
      Module.finrank (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistConstants (Fq := Fq) p n) =
      Module.finrank Fq (twistConstants (Fq := Fq) p n) :=
    Module.finrank_mul_finrank Fq
      (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n)
  rw [finrank_twistFixedConstantsField (Fq := Fq) p n K a hdvd,
    finrank_twistConstants (Fq := Fq) p n] at hmul
  exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt ha) hmul

theorem finrank_twistFixedField_eq_orderOf (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) (hord : orderOf Δ = n / a) :
    Module.finrank (twistFixedField (Fq := Fq) p n K Δ)
      (twistCompositum (Fq := Fq) p n K) = n / a := by
  haveI : FiniteDimensional (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
    twistCompositum_finiteDimensional (Fq := Fq) p n K
  change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers Δ))
      (twistCompositum (Fq := Fq) p n K) = n / a
  rw [IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers Δ)]
  rw [Nat.card_zpowers, hord]

/-- The fixed constants `B` lie in the fixed field `T` when `Δ` acts as `Frob^a` on `D`. -/
theorem twistFixedConstants_subset_fixedField (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    (twistFixedConstantsField (Fq := Fq) p n K a : Set (twistCompositum (Fq := Fq) p n K)) ⊆
      (twistFixedField (Fq := Fq) p n K Δ : Set (twistCompositum (Fq := Fq) p n K)) := by
  intro y hy
  have hyθ : y ∈ twistFixedConstantsThetaField (Fq := Fq) p n K a := by
    unfold twistFixedConstantsThetaField
    exact IntermediateField.subset_adjoin (RatFunc Fq) _ hy
  exact mem_fixedField_zpowers_of_fixed Δ
    (fixedField_fixes_twistConstantsThetaField (Fq := Fq) p n K a Δ hΔD y hyθ)

/-- The inclusion ring hom from the fixed constants `B` into the fixed field `T`. -/
noncomputable def twistFixedConstantsToFixedField (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    twistFixedConstantsField (Fq := Fq) p n K a →+*
      twistFixedField (Fq := Fq) p n K Δ where
  toFun b := ⟨b.1, twistFixedConstants_subset_fixedField (Fq := Fq) p n K a Δ hΔD b.2⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := fun x y => by apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' := fun x y => by apply Subtype.ext; rfl

/-- The `B`-algebra structure on the fixed field `T`. -/
noncomputable def twistFixedConstantsAlgebraFixedField (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) :=
  (twistFixedConstantsToFixedField (Fq := Fq) p n K a Δ hΔD).toAlgebra

theorem twistFixedConstants_isScalarTower_fixedField (a : ℕ)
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
    IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K) := by
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  apply IsScalarTower.of_algebraMap_eq
  intro b
  rfl

/-- The `B[X]`-algebra structure on the fixed field `T` via `X ↦ θ`. -/
noncomputable def twistFixedConstantsPolynomialAlgebraFixedField (a : ℕ)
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
    Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) :=
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  (Polynomial.eval₂RingHom
    (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ))
    (algebraMap (RatFunc Fq) (twistFixedField (Fq := Fq) p n K Δ) RatFunc.X)).toAlgebra

theorem twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower (a : ℕ)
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
    IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) := by
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
      (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  apply IsScalarTower.of_algebraMap_eq
  intro b
  change algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) b =
    Polynomial.eval₂RingHom
      (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
        (twistFixedField (Fq := Fq) p n K Δ))
      (algebraMap (RatFunc Fq) (twistFixedField (Fq := Fq) p n K Δ) RatFunc.X)
      (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) b)
  simp

/-- The `D[X]`-algebra structure on `L` via `X ↦ θ`. -/
noncomputable def twistPolynomialAlgebraTwistCompositum :
    Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
  (Polynomial.eval₂RingHom
    (algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K))
    (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X)).toAlgebra

theorem twistPolynomialAlgebraTwistCompositum_isScalarTower :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    IsScalarTower (twistConstants (Fq := Fq) p n)
      (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) := by
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
      (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  apply IsScalarTower.of_algebraMap_eq
  intro d
  change algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) d =
    Polynomial.eval₂RingHom
      (algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K))
      (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X)
      (algebraMap (twistConstants (Fq := Fq) p n)
        (Polynomial (twistConstants (Fq := Fq) p n)) d)
  simp

/-- Compatibility of the polynomial algebra structures on `T` and `L` with the fixed-constant
and twist-constant embeddings. -/
theorem twistPolynomialAlgebra_compatibility (a : ℕ)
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
    (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K)).comp
      (Polynomial.mapRingHom
        (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
          (twistConstants (Fq := Fq) p n))) =
      (algebraMap (twistFixedField (Fq := Fq) p n K Δ)
          (twistCompositum (Fq := Fq) p n K)).comp
        (algebraMap (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
          (twistFixedField (Fq := Fq) p n K Δ)) := by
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
      (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  apply Polynomial.ringHom_ext
  · intro b
    change (Polynomial.eval₂RingHom
        (algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K))
        (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X))
        (Polynomial.mapRingHom
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistConstants (Fq := Fq) p n)) (Polynomial.C b)) =
      algebraMap (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K)
        ((Polynomial.eval₂RingHom
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistFixedField (Fq := Fq) p n K Δ))
          (algebraMap (RatFunc Fq) (twistFixedField (Fq := Fq) p n K Δ) RatFunc.X))
          (Polynomial.C b))
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.eval₂_C]
    rw [← IsScalarTower.algebraMap_apply (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K)]
    rw [← IsScalarTower.algebraMap_apply (twistFixedConstantsField (Fq := Fq) p n K a)
      (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K)]
  · have hDL : algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) =
        Polynomial.eval₂RingHom
          (algebraMap (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K))
          (algebraMap (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) RatFunc.X) := rfl
    have hBT : algebraMap (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ) =
        Polynomial.eval₂RingHom
          (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a)
            (twistFixedField (Fq := Fq) p n K Δ))
          (algebraMap (RatFunc Fq) (twistFixedField (Fq := Fq) p n K Δ) RatFunc.X) := rfl
    simp only [RingHom.comp_apply, hDL, hBT, Polynomial.coe_mapRingHom, Polynomial.map_X,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact (IsScalarTower.algebraMap_apply (RatFunc Fq)
      (twistFixedField (Fq := Fq) p n K Δ)
      (twistCompositum (Fq := Fq) p n K) RatFunc.X).symm

set_option maxHeartbeats 1000000 in
/-- **T04b-1a.** The product `B`-algebra map
`O_T ⊗_B D → O_L` between the integral closures of `B[θ]` in `T` and `D[θ]` in `L`. -/
noncomputable def twistIntegralClosureProductMap (a : ℕ)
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
        (twistConstants (Fq := Fq) p n) →ₐ[twistFixedConstantsField (Fq := Fq) p n K a]
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) := by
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
  exact integralClosureTensorProductMap
    (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD)

set_option maxHeartbeats 1000000 in
@[simp]
theorem twistIntegralClosureProductMap_tmul (a : ℕ)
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
    ∀ (x : integralClosure
        (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a))
        (twistFixedField (Fq := Fq) p n K Δ))
      (d : twistConstants (Fq := Fq) p n),
    twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
        (x ⊗ₜ[twistFixedConstantsField (Fq := Fq) p n K a] d) =
      (integralClosureMap
        (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) *
        (integralClosureConstMap (B := twistFixedConstantsField (Fq := Fq) p n K a)
          (D := twistConstants (Fq := Fq) p n)
          (L := twistCompositum (Fq := Fq) p n K) d) := by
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
  intro x d
  exact integralClosureTensorProductMap_tmul
    (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x d

/-- The image of `D(θ)` in `L` is generated over `Fq(θ)` by the embedded constants `D`. -/
theorem twistRationalFieldRange_eq_adjoin_constants :
    (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange =
      IntermediateField.adjoin (RatFunc Fq)
        (Set.range (twistConstantsToCompositumAlgHom (Fq := Fq) p n K)) := by
  let D := twistConstants (Fq := Fq) p n
  let E := twistRational (Fq := Fq) p n
  let fD := twistRationalToCompositumAlgHom (Fq := Fq) p n K
  have htop : (⊤ : IntermediateField (RatFunc Fq) E) =
      IntermediateField.adjoin (RatFunc Fq)
        (Set.range (fun d : D => algebraMap D E d)) :=
    (ratFunc_eq_adjoin_constants (Fq := Fq) p n).symm
  rw [AlgHom.fieldRange_eq_map, htop, IntermediateField.adjoin_map]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨algebraMap D E d, ⟨d, rfl⟩, rfl⟩



set_option maxHeartbeats 3000000 in
/-- **T04b-1b.** The product `B`-algebra map `O_T ⊗_B D → O_L` is injective. -/
theorem twistIntegralClosureProductMap_injective (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    Function.Injective (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD) := by
  classical
  let B := twistFixedConstantsField (Fq := Fq) p n K a
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let T := twistFixedField (Fq := Fq) p n K Δ
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower B (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower D (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : IsScalarTower B D L :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower B T L :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B (integralClosure (Polynomial D) L) :=
    Algebra.restrictScalars B D (integralClosure (Polynomial D) L)
  letI : IsScalarTower B D (integralClosure (Polynomial D) L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let natMap : T ⊗[B] D →ₐ[T] L :=
    fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
  haveI : IsScalarTower (RatFunc Fq) T L := by infer_instance
  haveI hFinTL : FiniteDimensional T L := by
    haveI : FiniteDimensional (RatFunc Fq) L :=
      twistCompositum_finiteDimensional (Fq := Fq) p n K
    exact FiniteDimensional.right (RatFunc Fq) T L
  haveI : Algebra.IsAlgebraic T L := Algebra.IsAlgebraic.of_finite T L
  have hfield : Function.Injective natMap := by
    have hjoin : T ⊔ (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange = ⊤ :=
      fixedField_sup_twistRational_eq_top (Fq := Fq) p n K a hdvd Δ hΔD hord
    let R := natMap.range
    let F : IntermediateField T L :=
      R.toIntermediateField fun x hx =>
        R.inv_mem_of_algebraic (x := ⟨x, hx⟩)
          (by simpa using (Algebra.IsAlgebraic.isAlgebraic (R := T) x))
    have hFs : F.toSubalgebra = R := toSubalgebra_toIntermediateField _ _
    let Fk : IntermediateField (RatFunc Fq) L := F.restrictScalars (RatFunc Fq)
    have hTle : T ≤ Fk := by
      intro t ht
      exact F.algebraMap_mem ⟨t, ht⟩
    have hDθle : (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange ≤ Fk := by
      rw [twistRationalFieldRange_eq_adjoin_constants]
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rcases hx with ⟨d, rfl⟩
      have hx_eq : natMap ((1 : T) ⊗ₜ[B] d) =
          twistConstantsToCompositumAlgHom (Fq := Fq) p n K d := by
        change fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
          ((1 : T) ⊗ₜ[B] d) = _
        rw [fieldTensorProductMap_tmul]
        simp only [map_one, one_mul]
        rfl
      change twistConstantsToCompositumAlgHom (Fq := Fq) p n K d ∈ F
      change twistConstantsToCompositumAlgHom (Fq := Fq) p n K d ∈ R
      exact ⟨(1 : T) ⊗ₜ[B] d, hx_eq⟩
    have hFk_top : Fk = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hjoin]
      exact sup_le hTle hDθle
    have hF_top : F = ⊤ := by
      apply eq_top_iff.mpr
      intro x hx
      have hx' : x ∈ Fk := by rw [hFk_top]; trivial
      exact hx'
    have hR_top : natMap.range = ⊤ := by
      change R = ⊤
      rw [← hFs, hF_top]
      rfl
    have hsurj : Function.Surjective natMap :=
      (AlgHom.range_eq_top (f := natMap)).mp hR_top
    have hfin_dom : Module.finrank T (T ⊗[B] D) = Module.finrank B D :=
      Module.finrank_baseChange (R := T) (S := B) (M' := D)
    have hfinBD : Module.finrank B D = n / a := by
      simpa [B, D] using
        (finrank_twistConstants_over_fixedConstants (Fq := Fq) p n K a hdvd)
    have hfinTL : Module.finrank T L = n / a := by
      simpa [T, L] using
        (finrank_twistFixedField_eq_orderOf (Fq := Fq) p n K a Δ hord)
    have hdim : Module.finrank T (T ⊗[B] D) = Module.finrank T L := by
      rw [hfin_dom, hfinBD, hfinTL]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact integralClosureTensorProductMap_injective (B := B) (D := D) (T := T) (L := L)
    (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) hfield

set_option maxHeartbeats 3000000 in
/-- The field-level tensor map `T ⊗_B D → L` is bijective for the twist fixed field and
constant field. -/
theorem twistFieldTensorProductMap_bijective (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    let B := twistFixedConstantsField (Fq := Fq) p n K a
    let D := twistConstants (Fq := Fq) p n
    let L := twistCompositum (Fq := Fq) p n K
    let T := twistFixedField (Fq := Fq) p n K Δ
    letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    letI : IsScalarTower B D L :=
      twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
    letI : IsScalarTower B T L :=
      twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
    Function.Bijective (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)) := by
  classical
  let B := twistFixedConstantsField (Fq := Fq) p n K a
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let T := twistFixedField (Fq := Fq) p n K Δ
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : IsScalarTower B D L :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower B T L :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  let natMap : T ⊗[B] D →ₐ[T] L :=
    fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
  haveI : IsScalarTower (RatFunc Fq) T L := by infer_instance
  haveI hFinTL : FiniteDimensional T L := by
    haveI : FiniteDimensional (RatFunc Fq) L :=
      twistCompositum_finiteDimensional (Fq := Fq) p n K
    exact FiniteDimensional.right (RatFunc Fq) T L
  haveI : Algebra.IsAlgebraic T L := Algebra.IsAlgebraic.of_finite T L
  have hjoin : T ⊔ (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange = ⊤ :=
    fixedField_sup_twistRational_eq_top (Fq := Fq) p n K a hdvd Δ hΔD hord
  have hsurj : Function.Surjective natMap := by
    let R := natMap.range
    let F : IntermediateField T L :=
      R.toIntermediateField fun x hx =>
        R.inv_mem_of_algebraic (x := ⟨x, hx⟩)
          (by simpa using (Algebra.IsAlgebraic.isAlgebraic (R := T) x))
    have hFs : F.toSubalgebra = R := toSubalgebra_toIntermediateField _ _
    let Fk : IntermediateField (RatFunc Fq) L := F.restrictScalars (RatFunc Fq)
    have hTle : T ≤ Fk := by
      intro t ht
      exact F.algebraMap_mem ⟨t, ht⟩
    have hDθle : (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange ≤ Fk := by
      rw [twistRationalFieldRange_eq_adjoin_constants]
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rcases hx with ⟨d, rfl⟩
      have hx_eq : natMap ((1 : T) ⊗ₜ[B] d) =
          twistConstantsToCompositumAlgHom (Fq := Fq) p n K d := by
        change fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
          ((1 : T) ⊗ₜ[B] d) = _
        rw [fieldTensorProductMap_tmul]
        simp only [map_one, one_mul]
        rfl
      change twistConstantsToCompositumAlgHom (Fq := Fq) p n K d ∈ F
      change twistConstantsToCompositumAlgHom (Fq := Fq) p n K d ∈ R
      exact ⟨(1 : T) ⊗ₜ[B] d, hx_eq⟩
    have hFk_top : Fk = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hjoin]
      exact sup_le hTle hDθle
    have hF_top : F = ⊤ := by
      apply eq_top_iff.mpr
      intro x hx
      have hx' : x ∈ Fk := by rw [hFk_top]; trivial
      exact hx'
    have hR_top : natMap.range = ⊤ := by
      change R = ⊤
      rw [← hFs, hF_top]
      rfl
    exact (AlgHom.range_eq_top (f := natMap)).mp hR_top
  have hfin_dom : Module.finrank T (T ⊗[B] D) = Module.finrank B D :=
    Module.finrank_baseChange (R := T) (S := B) (M' := D)
  have hfinBD : Module.finrank B D = n / a := by
    simpa [B, D] using
      (finrank_twistConstants_over_fixedConstants (Fq := Fq) p n K a hdvd)
  have hfinTL : Module.finrank T L = n / a := by
    simpa [T, L] using
      (finrank_twistFixedField_eq_orderOf (Fq := Fq) p n K a Δ hord)
  have hdim : Module.finrank T (T ⊗[B] D) = Module.finrank T L := by
    rw [hfin_dom, hfinBD, hfinTL]
  have hinj : Function.Injective natMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

open scoped Matrix in
set_option maxHeartbeats 3000000 in
/-- Compatibility of the field trace with the constant-field trace along the twist fixed field:
for a constant `d ∈ D`, `Tr_{L/T}(d) = Tr_{D/B}(d)` (viewed in `T`). -/
theorem twistTrace_algebraMap_constants (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a)
    (d : twistConstants (Fq := Fq) p n) :
    let B := twistFixedConstantsField (Fq := Fq) p n K a
    let D := twistConstants (Fq := Fq) p n
    let L := twistCompositum (Fq := Fq) p n K
    let T := twistFixedField (Fq := Fq) p n K Δ
    letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    letI : IsScalarTower B D L :=
      twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
    letI : IsScalarTower B T L :=
      twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
    Algebra.trace T L (algebraMap D L d) =
      algebraMap B T (Algebra.trace B D d) := by
  dsimp only
  classical
  let B := twistFixedConstantsField (Fq := Fq) p n K a
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let T := twistFixedField (Fq := Fq) p n K Δ
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : IsScalarTower B D L :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower B T L :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  have hbi : Function.Bijective
      (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)) :=
    twistFieldTensorProductMap_bijective (Fq := Fq) p n K a hdvd Δ hΔD hord
  let eqMap : T ⊗[B] D ≃ₐ[T] L :=
    AlgEquiv.ofBijective (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)) hbi
  let e : Module.Basis (Fin (Module.finrank B D)) B D := Module.finBasis B D
  let bT : Module.Basis (Fin (Module.finrank B D)) T L := (e.baseChange T).map eqMap.toLinearEquiv
  have hbT_apply (i : Fin (Module.finrank B D)) :
      bT i = algebraMap D L (e i) := by
    change eqMap (e.baseChange T i) = _
    rw [Module.Basis.baseChange_apply]
    change fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)
      ((1 : T) ⊗ₜ[B] e i) = _
    rw [fieldTensorProductMap_tmul]
    simp
  have hmat : (Algebra.leftMulMatrix bT (algebraMap D L d) :
        Matrix (Fin (Module.finrank B D)) (Fin (Module.finrank B D)) T) =
      (Algebra.leftMulMatrix e d).map (algebraMap B T) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply]
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    -- coordinates through eqMap
    have hrepr (x : T ⊗[B] D) (k : Fin (Module.finrank B D)) :
        bT.repr (eqMap x) k = (e.baseChange T).repr x k := by
      change ((eqMap.toLinearEquiv.symm.trans (e.baseChange T).repr) (eqMap x)) k = _
      rw [LinearEquiv.trans_apply]
      have hx' : eqMap.toLinearEquiv.symm (eqMap x) = x :=
        eqMap.toLinearEquiv.symm_apply_apply x
      rw [hx']
    have hbTj : bT j = eqMap ((1 : T) ⊗ₜ[B] e j) := by
      rw [hbT_apply]
      rw [show eqMap ((1 : T) ⊗ₜ[B] e j) =
          fieldTensorProductMap (B := B) (D := D) (T := T) (L := L) _ from
        AlgEquiv.ofBijective_apply _ _ _]
      rw [fieldTensorProductMap_tmul]
      simp
    have hd_eq : algebraMap D L d = eqMap ((1 : T) ⊗ₜ[B] d) := by
      rw [show eqMap ((1 : T) ⊗ₜ[B] d) =
          fieldTensorProductMap (B := B) (D := D) (T := T) (L := L) _ from
        AlgEquiv.ofBijective_apply _ _ _]
      rw [fieldTensorProductMap_tmul]
      simp
    have harg : algebraMap D L d * bT j = eqMap ((1 : T) ⊗ₜ[B] (d * e j)) := by
      rw [hd_eq, hbTj, ← map_mul]
      congr 1
      simp
    rw [harg, hrepr, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  -- Now compare traces via matrices.
  rw [Algebra.trace_eq_matrix_trace bT, Algebra.trace_eq_matrix_trace e]
  rw [hmat]
  -- trace of map matrix under algebraMap B T equals algebraMap B T of trace
  exact (AddMonoidHom.map_trace (algebraMap B T : B →+* T)
    (Algebra.leftMulMatrix e d)).symm

set_option maxHeartbeats 4000000 in
/-- **T04b-2.** The product `B`-algebra map `O_T ⊗_B D → O_L` is surjective. -/
theorem twistIntegralClosureProductMap_surjective (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    Function.Surjective (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD) := by
  classical
  let B := twistFixedConstantsField (Fq := Fq) p n K a
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let T := twistFixedField (Fq := Fq) p n K Δ
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower B (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower D (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : IsScalarTower B D L :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower B T L :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B (integralClosure (Polynomial D) L) :=
    Algebra.restrictScalars B D (integralClosure (Polynomial D) L)
  letI : IsScalarTower B D (integralClosure (Polynomial D) L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let O_T := integralClosure (Polynomial B) T
  let O_L := integralClosure (Polynomial D) L
  -- The `B[X]`-algebra structure on `L` through `D[X]`, compatible with that on `T`.
  letI : Algebra (Polynomial B) (Polynomial D) := Polynomial.algebra B D
  letI : Algebra (Polynomial B) L :=
    Algebra.restrictScalars (Polynomial B) (Polynomial D) L
  have hcomp := twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD
  haveI hSTRL : IsScalarTower (Polynomial B) T L := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    change algebraMap (Polynomial D) L (algebraMap (Polynomial B) (Polynomial D) p) =
      algebraMap T L (algebraMap (Polynomial B) T p)
    rw [Polynomial.algebraMap_def]
    exact congrArg (fun f : Polynomial B →+* L => f p) hcomp
  haveI hSTBL : IsScalarTower B (Polynomial B) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    change algebraMap B L b =
      algebraMap (Polynomial D) L (algebraMap (Polynomial B) (Polynomial D)
        (algebraMap B (Polynomial B) b))
    rw [Polynomial.algebraMap_def]
    change algebraMap B L b =
      algebraMap (Polynomial D) L
        (Polynomial.mapRingHom (algebraMap B D) (algebraMap B (Polynomial B) b))
    rw [Polynomial.algebraMap_eq]
    change algebraMap B L b =
      algebraMap (Polynomial D) L
        (Polynomial.mapRingHom (algebraMap B D) (Polynomial.C b))
    rw [show Polynomial.mapRingHom (algebraMap B D) (Polynomial.C b) =
        Polynomial.C (algebraMap B D b) from by simp]
    rw [← Polynomial.algebraMap_eq]
    rw [← IsScalarTower.algebraMap_apply D (Polynomial D) L (algebraMap B D b)]
    exact IsScalarTower.algebraMap_apply B D L b
  haveI hSTPDL : IsScalarTower (Polynomial B) (Polynomial D) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Integrality of `D[X]` over `B[X]`.
  haveI hFinBD : Module.Finite B D := Module.Finite.of_finite
  haveI hIntBD : Algebra.IsIntegral B D := Algebra.IsIntegral.of_finite B D
  haveI hIntPoly : Algebra.IsIntegral (Polynomial B) (Polynomial D) := inferInstance
  have hbi : Function.Bijective
      (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)) :=
    twistFieldTensorProductMap_bijective (Fq := Fq) p n K a hdvd Δ hΔD hord
  let eqMap : T ⊗[B] D ≃ₐ[T] L :=
    AlgEquiv.ofBijective (fieldTensorProductMap (B := B) (D := D) (T := T) (L := L)) hbi
  let e : Module.Basis (Fin (Module.finrank B D)) B D := Module.finBasis B D
  let bT : Module.Basis (Fin (Module.finrank B D)) T L := (e.baseChange T).map eqMap.toLinearEquiv
  have hbT_apply (i : Fin (Module.finrank B D)) :
      bT i = algebraMap D L (e i) := by
    change eqMap (e.baseChange T i) = _
    rw [Module.Basis.baseChange_apply]
    rw [show eqMap ((1 : T) ⊗ₜ[B] e i) =
        fieldTensorProductMap (B := B) (D := D) (T := T) (L := L) _ from
      AlgEquiv.ofBijective_apply _ _ _]
    rw [fieldTensorProductMap_tmul]
    simp
  haveI : FiniteDimensional T L := by
    haveI : FiniteDimensional (RatFunc Fq) L :=
      twistCompositum_finiteDimensional (Fq := Fq) p n K
    exact FiniteDimensional.right (RatFunc Fq) T L
  haveI hGalL : IsGalois (RatFunc Fq) L :=
    isGalois_twistCompositum (Fq := Fq) p n K
  haveI hGalTL : IsGalois T L :=
    IsGalois.tower_top_of_isGalois (RatFunc Fq) T L
  haveI : Algebra.IsSeparable T L := inferInstance
  -- Trace-dual vectors of the lifted basis are the constants' trace-dual vectors.
  have hdual : (bT.traceDual : Fin (Module.finrank B D) → L) =
      fun i => algebraMap D L (e.traceDual i) := by
    rw [Module.Basis.traceDual_eq_iff]
    intro i j
    rw [Algebra.traceForm_apply, hbT_apply j, ← map_mul]
    rw [twistTrace_algebraMap_constants (Fq := Fq) p n K a hdvd Δ hΔD hord
      (e.traceDual i * e j)]
    rw [Module.Basis.trace_traceDual_mul e i j]
    split <;> simp
  have htrace_int (i : Fin (Module.finrank B D)) :
      IsIntegral (Polynomial B) (bT.traceDual i) := by
    rw [show bT.traceDual i = algebraMap D L (e.traceDual i) from congrFun hdual i]
    have hdint : IsIntegral B (e.traceDual i) :=
      Algebra.IsIntegral.isIntegral (e.traceDual i)
    have hdL : IsIntegral B (algebraMap D L (e.traceDual i)) :=
      IsIntegral.map (IsScalarTower.toAlgHom B D L) hdint
    exact IsIntegral.tower_top (A := Polynomial B) hdL
  -- Surjectivity: expand an arbitrary integral element in the lifted basis.
  intro y
  have hy_intR : IsIntegral (Polynomial B) y.1 := by
    apply isIntegral_trans (R := Polynomial B) (A := Polynomial D) y.1
    exact y.2
  have hcoord (i : Fin (Module.finrank B D)) :
      IsIntegral (Polynomial B) (bT.repr y.1 i) :=
    CarlitzAxSchanuel.Arithmetic.isIntegral_repr_of_isIntegral_traceDual
      (R := Polynomial B) (T := T) (L := L) (b := bT) hy_intR i (htrace_int i)
  let c : Fin (Module.finrank B D) → O_T := fun i =>
    ⟨bT.repr y.1 i, hcoord i⟩
  let u : O_T ⊗[B] D := ∑ i, c i ⊗ₜ[B] e i
  refine ⟨u, ?_⟩
  apply Subtype.ext
  have hprod : ((twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD u : O_L) : L) =
      ∑ i, algebraMap T L (bT.repr y.1 i) * bT i := by
    change (Subalgebra.val O_L)
      (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
        (∑ i, c i ⊗ₜ[B] e i)) =
      ∑ i, algebraMap T L (bT.repr y.1 i) * bT i
    have hsum_map : twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
        (∑ i, c i ⊗ₜ[B] e i) =
        ∑ i, twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
          (c i ⊗ₜ[B] e i) :=
      map_sum (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD)
        (fun i => c i ⊗ₜ[B] e i) Finset.univ
    have hsum_val : (Subalgebra.val O_L)
        (∑ i, twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
          (c i ⊗ₜ[B] e i)) =
        ∑ i, (Subalgebra.val O_L)
          (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
            (c i ⊗ₜ[B] e i)) :=
      map_sum (Subalgebra.val O_L)
        (fun i => twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
          (c i ⊗ₜ[B] e i)) Finset.univ
    rw [hsum_map, hsum_val]
    apply Finset.sum_congr rfl
    intro i hi
    have hti := twistIntegralClosureProductMap_tmul (Fq := Fq) p n K a Δ hΔD (c i) (e i)
    have hv : (Subalgebra.val O_L)
        (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD (c i ⊗ₜ[B] e i)) =
        (integralClosureMap (twistPolynomialAlgebra_compatibility
            (Fq := Fq) p n K a Δ hΔD) (c i) : L) *
          (integralClosureConstMap (B := B) (D := D) (L := L) (e i) : L) := by
      rw [hti]
      rfl
    rw [hv, integralClosureMap_coe, integralClosureConstMap_coe, hbT_apply]
  rw [hprod]
  rw [show (∑ i, algebraMap T L (bT.repr y.1 i) * bT i) = y.1 by
    simpa [Algebra.smul_def] using bT.sum_repr y.1]

/-- **T04b-1b + T04b-2.** The product `B`-algebra map `O_T ⊗_B D → O_L` is bijective. -/
theorem twistIntegralClosureProductMap_bijective (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    Function.Bijective (twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD) :=
  ⟨twistIntegralClosureProductMap_injective (Fq := Fq) p n K a hdvd Δ hΔD hord,
    twistIntegralClosureProductMap_surjective (Fq := Fq) p n K a hdvd Δ hΔD hord⟩

end TwistSpecialization

end CarlitzAxSchanuel.Chebotarev
