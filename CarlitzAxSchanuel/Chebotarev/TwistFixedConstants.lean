module

public import CarlitzAxSchanuel.Chebotarev.TwistOrder
public import CarlitzAxSchanuel.Chebotarev.FixedFieldConstants

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! # T03a instantiation: full constants of the fixed field `T = L ^ <Δ>`

Using the compatible lift of T02b-1b/T02b-2, this file instantiates the conditional
theorems of `FixedFieldConstants` for `n = a * orderOf σ`: the fixed field
`T = L ^ <Δ>` has full constants equal to the image of the fixed field of `Frob_q^a`
in `D`, with `F_q`-rank `a` and cardinality `q^a`. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Existence of a compatible lift with both restriction laws, order identities, and the
constants action written with `Frob_q ^ a`. -/
theorem exists_compatible_lift_twistFixedData
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p (a * orderOf σ) K x) =
        embedKToCompositum (Fq := Fq) p (a * orderOf σ) K (σ x)) ∧
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
              (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) ∧
      Δ ^ orderOf σ = 1 ∧ orderOf Δ = orderOf σ := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hK, hDθ, hpow, hord⟩ :=
    exists_compatible_lift_twistCompositum_orderOf (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hK, fun c => ?_, hpow, hord⟩
  change Δ (embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
      (algebraMap (twistConstants (Fq := Fq) p (a * orderOf σ))
        (twistRational (Fq := Fq) p (a * orderOf σ)) c)) =
    embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
      (algebraMap (twistConstants (Fq := Fq) p (a * orderOf σ))
        (twistRational (Fq := Fq) p (a * orderOf σ))
        (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
          (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c))
  rw [hDθ]
  have happly := twistFrobeniusRatFunc_apply_algebraMap (Fq := Fq) p
    (a * orderOf σ) a c
  change embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
      (twistFrobeniusRatFunc (Fq := Fq) p (a * orderOf σ) a
        (algebraMap (twistConstants (Fq := Fq) p (a * orderOf σ))
          (twistRational (Fq := Fq) p (a * orderOf σ)) c)) =
    embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
      (algebraMap (twistConstants (Fq := Fq) p (a * orderOf σ))
        (twistRational (Fq := Fq) p (a * orderOf σ))
        (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
          (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c))
  rw [happly]
  rfl

/-- **T03a.** For the compatible lift `Δ` on `L = K · D(θ)` with `D = F_{q^(a * order σ)}`,
the `F_q`-rank of the full constant field of `T = L ^ <Δ>` is `a`. -/
theorem finrank_algebraicClosure_twistFixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∀ (Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K),
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
              (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) →
      let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
        IntermediateField.fixedField (Subgroup.zpowers Δ)
      Module.finrank Fq (algebraicClosure Fq T) = a := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  intro Δ hΔD
  have hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ :=
    finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat
  have hdvd : a ∣ a * orderOf σ := dvd_mul_right a (orderOf σ)
  exact finrank_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K a hdiv hdvd Δ hΔD

/-- **T03a.** For the compatible lift `Δ`, the full constant field of `T = L ^ <Δ>` has
cardinality `q^a`. -/
theorem natCard_algebraicClosure_twistFixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∀ (Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K),
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
              (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) →
      let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
        IntermediateField.fixedField (Subgroup.zpowers Δ)
      Nat.card (algebraicClosure Fq T) = Fintype.card Fq ^ a := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  intro Δ hΔD
  have hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ :=
    finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat
  have hdvd : a ∣ a * orderOf σ := dvd_mul_right a (orderOf σ)
  exact natCard_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K a hdiv hdvd Δ hΔD

/-- **T03a, packaged with existence.** There exists a compatible lift `Δ` of `σ` and the
`q^a`-Frobenius such that `T = L ^ <Δ>` has full constants of `F_q`-rank `a` and
cardinality `q^a`. -/
theorem exists_compatible_lift_twistFixedConstants
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p (a * orderOf σ) K x) =
        embedKToCompositum (Fq := Fq) p (a * orderOf σ) K (σ x)) ∧
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
              (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) ∧
      orderOf Δ = orderOf σ ∧
      Module.finrank Fq (algebraicClosure Fq
          (IntermediateField.fixedField (Subgroup.zpowers Δ))) = a ∧
      Nat.card (algebraicClosure Fq
          (IntermediateField.fixedField (Subgroup.zpowers Δ))) = Fintype.card Fq ^ a := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hK, hDc, _hpow, hord⟩ :=
    exists_compatible_lift_twistFixedData (Fq := Fq) p K σ ha hcompat
  have hfin := finrank_algebraicClosure_twistFixedField (Fq := Fq) p K σ ha hcompat Δ hDc
  have hcard := natCard_algebraicClosure_twistFixedField (Fq := Fq) p K σ ha hcompat Δ hDc
  exact ⟨Δ, hK, hDc, hord, hfin, hcard⟩

end CarlitzAxSchanuel.Chebotarev
