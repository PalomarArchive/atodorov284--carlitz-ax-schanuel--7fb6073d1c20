module

public import CarlitzAxSchanuel.Chebotarev.TwistFixedConstants
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField

@[expose] public section

/-! # Function-field data for `T / B` (G02a-1a)

For the compatible lift `Δ` on `L = K · D(θ)`, let `T = L ^ <Δ>` and let
`B = algebraicClosure Fq T` be the full constant field of `T` (of cardinality `q^a` by T03a).
This file packages `T` as an algebraic function field over `B` for the Tau Ceti two-chart
constructor: `IsFunctionField B T`, `Finite B`, `PerfectField B`, and an explicit
transcendental element `x` with `x ≠ 0` and `FiniteDimensional B⟮x⟯ T`. -/

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **G02a-1a auxiliary.** The fixed field is an algebraic function field over its full
constant field. -/
theorem isFunctionField_algebraicClosure_fixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let B : IntermediateField Fq T := algebraicClosure Fq T
    TauCeti.IsFunctionField B T := by
  classical
  intro T B
  let L := twistCompositum (Fq := Fq) p n K
  haveI : FiniteDimensional (RatFunc Fq) T := IntermediateField.finiteDimensional_left T
  have hF0 : TauCeti.IsFunctionField Fq (RatFunc Fq) := TauCeti.IsFunctionField.ratFunc Fq
  have hFT : TauCeti.IsFunctionField Fq T :=
    TauCeti.IsFunctionField.finite_extension (k := Fq) (F := RatFunc Fq) (E := T) hF0
  haveI : Algebra.IsAlgebraic Fq B := by
    constructor
    intro x
    exact (Subalgebra.isAlgebraic_iff_isAlgebraic_val (S := B.toSubalgebra) (x := x)).mpr
      (mem_algebraicClosure_iff'.mp x.2).isAlgebraic
  exact hFT.of_isAlgebraic (k' := B)

/-- **G02a-1a.** Packaged function-field data for `T / B`. -/
theorem exists_functionFieldData_twistFixed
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
       TauCeti.IsFunctionField B T ∧ Finite B ∧ PerfectField B ∧
         Nat.card B = Fintype.card Fq ^ a ∧
         ∃ x : T, Transcendental B x ∧ x ≠ 0 ∧ FiniteDimensional B⟮x⟯ T) := by
  classical
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, _hK, hDc, _hord, _hfin, hcard⟩ :=
    exists_compatible_lift_twistFixedConstants (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hDc, ?_⟩
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
    IntermediateField.fixedField (Subgroup.zpowers Δ)
  let B : IntermediateField Fq T := algebraicClosure Fq T
  have hFB : TauCeti.IsFunctionField B T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ
  haveI : Finite B := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact pow_ne_zero _ (Fintype.card_ne_zero)
  haveI : PerfectField B := inferInstance
  refine ⟨hFB, inferInstance, inferInstance, hcard, ?_⟩
  obtain ⟨x, hx⟩ := hFB.exists_transcendental
  have hfin : FiniteDimensional B⟮x⟯ T := hFB.finiteDimensional_adjoin hx
  exact ⟨x, hx, by rintro rfl; exact hx isAlgebraic_zero, hfin⟩

end CarlitzAxSchanuel.Chebotarev
