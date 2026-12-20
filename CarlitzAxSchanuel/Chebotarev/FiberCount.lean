module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.NumberTheory.FunctionField

@[expose] public section

/-! # Evaluation fibers of finite free algebras -/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial

/-- Distinct algebra maps to a field are linearly independent. Evaluating each on a free
basis bounds the number of maps by the rank. -/
theorem cardinalMk_algHom_le_finrank_of_free {R A F : Type*} [CommRing R]
    [StrongRankCondition R] [CommRing A] [Algebra R A] [Module.Free R A]
    [Module.Finite R A] [Field F] [Algebra R F] :
    Cardinal.mk (A →ₐ[R] F) ≤ Module.finrank R A := by
  let b := Module.finBasis R A
  let coordinates : (A →ₗ[R] F) ≃ₗ[F] (Fin (Module.finrank R A) → F) := (b.constr F).symm
  have h := (linearIndependent_algHom_toLinearMap R A F).map' coordinates.toLinearMap
    (LinearMap.ker_eq_bot.mpr coordinates.injective)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.cardinalMk_le_finrank

/-- For a fixed value of `X`, the corresponding evaluation fiber has cardinality at most
the rank of the finite free algebra over the polynomial ring. -/
theorem cardinalMk_evalFiber_le_finrank {B A F : Type*} [Field B] [CommRing A]
    [Algebra B A] [Algebra B[X] A] [IsScalarTower B B[X] A]
    [Module.Free B[X] A] [Module.Finite B[X] A] [Field F] [Algebra B F] (x : F) :
    Cardinal.mk {φ : A →ₐ[B] F // φ (algebraMap B[X] A X) = x} ≤ Module.finrank B[X] A := by
  let baseMap : B[X] →ₐ[B] A := IsScalarTower.toAlgHom _ _ _
  let algebraEval : Algebra B[X] F := (aeval x).toRingHom.toAlgebra
  let lift (φ : {φ : A →ₐ[B] F // φ (algebraMap B[X] A X) = x}) : A →ₐ[B[X]] F :=
    { φ.1.toRingHom with
      commutes' := fun p => DFunLike.congr_fun
        (Polynomial.algHom_ext (f := φ.1.comp baseMap) (g := aeval x) (by
          rw [aeval_X]
          exact φ.2)) p }
  refine (Cardinal.mk_le_of_injective (f := lift) ?_).trans cardinalMk_algHom_le_finrank_of_free
  intro φ ψ h
  apply Subtype.ext
  ext a
  exact DFunLike.congr_fun h a

/-- The finite-place integral closure of a finite separable function field is finite free,
and its rank over the polynomial ring is the degree of the field extension. -/
theorem integralClosure_finite_free_rank {B K : Type*} [Field B] [Field K]
    [Algebra (RatFunc B) K] [Algebra B[X] K] [IsScalarTower B[X] (RatFunc B) K]
    [FiniteDimensional (RatFunc B) K] [Algebra.IsSeparable (RatFunc B) K] :
    Module.Finite B[X] (integralClosure B[X] K) ∧
      Module.Free B[X] (integralClosure B[X] K) ∧
      Module.finrank B[X] (integralClosure B[X] K) = Module.finrank (RatFunc B) K := by
  let torsionFree : Module.IsTorsionFree B[X] K := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq B[X] (RatFunc B) K]
    exact (FaithfulSMul.algebraMap_injective (RatFunc B) K).comp
      (IsFractionRing.injective B[X] (RatFunc B)))
  exact ⟨IsIntegralClosure.finite B[X] (RatFunc B) K _,
    IsIntegralClosure.module_free B[X] (RatFunc B) K _,
    IsIntegralClosure.rank B[X] (RatFunc B) K _⟩

/-- An evaluation fiber of the integral closure has cardinality at most the function-field
extension degree. -/
theorem cardinalMk_integralClosure_evalFiber_le_degree {B K F : Type*} [Field B] [Field K]
    [Algebra (RatFunc B) K] [Algebra B[X] K] [IsScalarTower B[X] (RatFunc B) K]
    [FiniteDimensional (RatFunc B) K] [Algebra.IsSeparable (RatFunc B) K]
    [Algebra B (integralClosure B[X] K)] [IsScalarTower B B[X] (integralClosure B[X] K)]
    [Field F] [Algebra B F] (x : F) :
    Cardinal.mk {φ : integralClosure B[X] K →ₐ[B] F //
      φ (algebraMap B[X] (integralClosure B[X] K) X) = x} ≤ Module.finrank (RatFunc B) K := by
  obtain ⟨hfinite, hfree, hrank⟩ := integralClosure_finite_free_rank (B := B) (K := K)
  rw [← hrank]
  exact cardinalMk_evalFiber_le_finrank x

end CarlitzAxSchanuel.Arithmetic
