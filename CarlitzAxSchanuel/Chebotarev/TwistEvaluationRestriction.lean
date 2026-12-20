module

public import CarlitzAxSchanuel.Chebotarev.TwistEvaluationFrobenius
public import CarlitzAxSchanuel.Chebotarev.Residue
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 4000000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial
open IntermediateField
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

/-- The ring hom `O_K → O_L` induced by the embedding `K → L` and coefficient extension
`Fq[X] → D[X]`. -/
noncomputable def twistEmbedIntegralClosure :
    letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    integralClosure (Polynomial Fq) K →+*
      integralClosure (Polynomial (twistConstants (Fq := Fq) p n))
        (twistCompositum (Fq := Fq) p n K) := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  letI : Algebra (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  let embK : K →ₐ[RatFunc Fq] L := embedKToCompositum (Fq := Fq) p n K
  let basePoly : Polynomial Fq →+* Polynomial D :=
    Polynomial.mapRingHom (algebraMap Fq D)
  have hcomp : (algebraMap (Polynomial D) L).comp basePoly =
      embK.toRingHom.comp (algebraMap (Polynomial Fq) K) := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.eval₂ (algebraMap D L) (algebraMap (RatFunc Fq) L RatFunc.X)
          (Polynomial.mapRingHom (algebraMap Fq D) (Polynomial.C c)) =
        embK (algebraMap (Polynomial Fq) K (Polynomial.C c))
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.eval₂_C]
      have hleft : algebraMap D L (algebraMap Fq D c) = algebraMap Fq L c :=
        (IsScalarTower.algebraMap_apply Fq D L c).symm
      rw [hleft]
      have hpoly : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c) =
          algebraMap Fq (RatFunc Fq) c := by
        rw [IsScalarTower.algebraMap_apply Fq (Polynomial Fq) (RatFunc Fq) c]
        rw [Polynomial.algebraMap_eq]
      have hCK : algebraMap (Polynomial Fq) K (Polynomial.C c) = algebraMap Fq K c := by
        rw [IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K (Polynomial.C c)]
        rw [hpoly]
        exact (IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c).symm
      rw [hCK]
      have hLK : algebraMap Fq K c = algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) :=
        IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c
      rw [hLK]
      rw [AlgHom.commutes embK (algebraMap Fq (RatFunc Fq) c)]
      exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L c
    · simp only [RingHom.comp_apply, basePoly, Polynomial.coe_mapRingHom, Polynomial.map_X]
      have hbaseX : (algebraMap (Polynomial D) L) Polynomial.X =
          algebraMap (RatFunc Fq) L RatFunc.X := by
        change Polynomial.eval₂ (algebraMap D L) (algebraMap (RatFunc Fq) L RatFunc.X)
          Polynomial.X = _
        rw [Polynomial.eval₂_X]
      rw [hbaseX]
      have hKX : algebraMap (Polynomial Fq) K Polynomial.X =
          algebraMap (RatFunc Fq) K RatFunc.X := by
        rw [IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K Polynomial.X,
          RatFunc.algebraMap_X]
      rw [hKX]
      exact (AlgHom.commutes embK RatFunc.X).symm
  exact
    { toFun := fun y =>
        ⟨embK (y : K),
          IsIntegral.map_of_comp_eq basePoly embK.toRingHom hcomp y.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun x y => by apply Subtype.ext; simp }

set_option maxHeartbeats 4000000 in
/-- **T05c (restriction to `O_K`).** Under the hypotheses of T05b and a lift `Δ` compatible
with `σ` on `K`, the restriction of the extended evaluation to `integralClosure Fq[X] K` is an
`Fq`-algebra homomorphism intertwining `σ` with the arithmetic `q^(am)`-Frobenius. -/
theorem exists_twistEvaluation_restrict_K (a : ℕ) (hdvd : a ∣ n)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hΔK : ∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K (σ x))
    (hord : orderOf Δ = n / a)
    (m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (F : Type*) [Field F] [Fintype F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcard : Fintype.card F = Fintype.card Fq ^ (a * m)) :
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
    letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
      ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
        (algebraMap Fq (Polynomial Fq))).toAlgebra
    letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
    (φ : integralClosure (Polynomial B) T →ₐ[B] F) →
    (ψ : integralClosure (Polynomial D) L →+* AlgebraicClosure F) →
    (∀ x : integralClosure (Polynomial B) T,
      ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
        algebraMap F (AlgebraicClosure F) (φ x)) →
    ∃ φK : integralClosure (Polynomial Fq) K →ₐ[Fq] AlgebraicClosure F,
      (∀ y : integralClosure (Polynomial Fq) K,
        φK y = ψ (twistEmbedIntegralClosure (Fq := Fq) p n K y)) ∧
      (∀ y : integralClosure (Polynomial Fq) K,
        φK ((σ.restrictScalars (Polynomial Fq)).mapIntegralClosure y) =
          (φK y) ^ (Fintype.card Fq ^ (a * m))) := by
  classical
  intro B D L T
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
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
  intro φ ψ hψ
  let Ω := AlgebraicClosure F
  let OK := integralClosure (Polynomial Fq) K
  let OL := integralClosure (Polynomial D) L
  let OT := integralClosure (Polynomial B) T
  let embOK : OK →+* OL := twistEmbedIntegralClosure (Fq := Fq) p n K
  let χ : OK →+* Ω := ψ.comp embOK
  -- T05b gives the Frobenius equality on `O_L`.
  have hT05b : ∀ y : OL,
      ψ (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD y) =
        (ψ y) ^ (Fintype.card Fq ^ (a * m)) :=
    twistExtendedEvaluation_intertwines_delta (Fq := Fq) p n K a hdvd Δ hΔD
      hord m hm hmod F hcard φ ψ hψ
  -- Constants of `O_K` map to the constants coming from `O_T` in `O_L`.
  have hconst (c : Fq) :
      embOK (algebraMap Fq OK c) =
        integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD)
          (algebraMap B OT (algebraMap Fq B c)) := by
    apply Subtype.ext
    change embedKToCompositum (Fq := Fq) p n K
        ((algebraMap Fq OK c : OK) : K) =
      algebraMap T L ((algebraMap B OT (algebraMap Fq B c) : OT) : T)
    have hOKK : ((algebraMap Fq OK c : OK) : K) = algebraMap Fq K c := by
      change (algebraMap (Polynomial Fq) K)
        (algebraMap Fq (Polynomial Fq) c) = algebraMap Fq K c
      have hpoly : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c) =
          algebraMap Fq (RatFunc Fq) c := by
        rw [IsScalarTower.algebraMap_apply Fq (Polynomial Fq) (RatFunc Fq) c,
          Polynomial.algebraMap_eq]
      have hCK : algebraMap (Polynomial Fq) K (Polynomial.C c) = algebraMap Fq K c := by
        rw [IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K (Polynomial.C c)]
        rw [hpoly]
        exact (IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c).symm
      rw [← Polynomial.C_eq_algebraMap]
      exact hCK
    rw [hOKK]
    have hleft : embedKToCompositum (Fq := Fq) p n K (algebraMap Fq K c) =
        algebraMap Fq L c := by
      rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c]
      rw [AlgHom.commutes (embedKToCompositum (Fq := Fq) p n K)
        (algebraMap Fq (RatFunc Fq) c)]
      exact (IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L c).symm
    rw [hleft]
    change algebraMap Fq L c = algebraMap T L (algebraMap B T (algebraMap Fq B c))
    rw [← IsScalarTower.algebraMap_apply B T L (algebraMap Fq B c)]
    exact (IsScalarTower.algebraMap_apply Fq B L c).symm
  have hχ_comm (c : Fq) : χ (algebraMap Fq OK c) = algebraMap Fq Ω c := by
    change ψ (embOK (algebraMap Fq OK c)) = algebraMap Fq Ω c
    rw [hconst c, hψ, AlgHom.commutes φ (algebraMap Fq B c)]
    rfl
  let φK : OK →ₐ[Fq] Ω := { χ with commutes' := hχ_comm }
  have hισ (y : OK) :
      twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD (embOK y) =
        embOK ((σ.restrictScalars (Polynomial Fq)).mapIntegralClosure y) := by
    apply Subtype.ext
    change Δ (embOK y : L) = (embOK
      ((σ.restrictScalars (Polynomial Fq)).mapIntegralClosure y) : L)
    change Δ (embedKToCompositum (Fq := Fq) p n K (y : K)) =
      embedKToCompositum (Fq := Fq) p n K
        (((σ.restrictScalars (Polynomial Fq)).mapIntegralClosure y : OK) : K)
    rw [AlgEquiv.coe_mapIntegralClosure]
    exact hΔK (y : K)
  refine ⟨φK, fun y => rfl, fun y => ?_⟩
  change ψ (embOK ((σ.restrictScalars (Polynomial Fq)).mapIntegralClosure y)) =
    (ψ (embOK y)) ^ (Fintype.card Fq ^ (a * m))
  rw [← hισ y]
  exact hT05b (embOK y)


set_option maxHeartbeats 4000000 in
/-- **T05c (prime in `frobPrimes`).** Restrict a twist evaluation to `O_K` and apply P01:
a monic irreducible polynomial `π` of degree `a*m` whose root is the image of the coordinate `X`
lies in `frobPrimes K σ (a*m)`. -/
theorem twistEvaluation_mem_frobPrimes (a : ℕ) (hdvd : a ∣ n)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hΔK : ∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K (σ x))
    (hord : orderOf Δ = n / a)
    (m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (F : Type*) [Field F] [Fintype F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcard : Fintype.card F = Fintype.card Fq ^ (a * m)) :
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
    letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
      ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
        (algebraMap Fq (Polynomial Fq))).toAlgebra
    letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
    (φ : integralClosure (Polynomial B) T →ₐ[B] F) →
    (ψ : integralClosure (Polynomial D) L →+* AlgebraicClosure F) →
    (∀ x : integralClosure (Polynomial B) T,
      ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
        algebraMap F (AlgebraicClosure F) (φ x)) →
    (π : Fq[X]) → π.Monic → Irreducible π → π.natDegree = a * m →
    aeval (algebraMap F (AlgebraicClosure F)
      (φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X))) π = 0 →
    π ∈ Arithmetic.frobPrimes (Fq := Fq) K σ (a * m) := by
  classical
  intro B D L T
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
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
  intro φ ψ hψ π hmonic hirr hdegree hroot
  let Ω := AlgebraicClosure F
  let OK := integralClosure (Polynomial Fq) K
  let OL := integralClosure (Polynomial D) L
  let OT := integralClosure (Polynomial B) T
  obtain ⟨φK, hφK, hfrob⟩ :=
    exists_twistEvaluation_restrict_K (Fq := Fq) p n K a hdvd σ Δ hΔD hΔK hord
      m hm hmod F hcard φ ψ hψ
  have hX : φK (algebraMap (Polynomial Fq) OK Polynomial.X) =
      algebraMap F Ω (φ (algebraMap (Polynomial B) OT Polynomial.X)) := by
    rw [hφK]
    have hmap : twistEmbedIntegralClosure (Fq := Fq) p n K
          (algebraMap (Polynomial Fq) OK Polynomial.X) =
        integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD)
          (algebraMap (Polynomial B) OT Polynomial.X) := by
      apply Subtype.ext
      change embedKToCompositum (Fq := Fq) p n K
          ((algebraMap (Polynomial Fq) OK Polynomial.X : OK) : K) =
        algebraMap T L ((algebraMap (Polynomial B) OT Polynomial.X : OT) : T)
      have hOKX : ((algebraMap (Polynomial Fq) OK Polynomial.X : OK) : K) =
          algebraMap (Polynomial Fq) K Polynomial.X := rfl
      have hTX : ((algebraMap (Polynomial B) OT Polynomial.X : OT) : T) =
          algebraMap (RatFunc Fq) T RatFunc.X := by
        change algebraMap (Polynomial B) T Polynomial.X =
          algebraMap (RatFunc Fq) T RatFunc.X
        change Polynomial.eval₂RingHom (algebraMap B T)
            (algebraMap (RatFunc Fq) T RatFunc.X) Polynomial.X = _
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [hOKX, hTX]
      have hKX : algebraMap (Polynomial Fq) K Polynomial.X =
          algebraMap (RatFunc Fq) K RatFunc.X := by
        rw [IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K Polynomial.X,
          RatFunc.algebraMap_X]
      rw [hKX]
      rw [AlgHom.commutes (embedKToCompositum (Fq := Fq) p n K) RatFunc.X]
      exact IsScalarTower.algebraMap_apply (RatFunc Fq) T L RatFunc.X
    rw [hmap]
    exact hψ _
  have hroot' : aeval (φK (algebraMap (Polynomial Fq) OK Polynomial.X)) π = 0 := by
    rw [hX]
    exact hroot
  exact Arithmetic.mem_frobPrimes_of_residueEvaluation (Fq := Fq) (K := K) (F := Ω)
    σ (a * m) π hmonic hirr hdegree φK hroot' hfrob


set_option maxHeartbeats 4000000 in
/-- **T05c (prime in `frobPrimes`, root form in `F`).** Variant of
`twistEvaluation_mem_frobPrimes` where the root condition is stated in the finite field `F`. -/
theorem twistEvaluation_mem_frobPrimes_of_root (a : ℕ) (hdvd : a ∣ n)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hΔK : ∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K (σ x))
    (hord : orderOf Δ = n / a)
    (m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (F : Type*) [Field F] [Fintype F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcard : Fintype.card F = Fintype.card Fq ^ (a * m)) :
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
    letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
      ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
        (algebraMap Fq (Polynomial Fq))).toAlgebra
    letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
    (φ : integralClosure (Polynomial B) T →ₐ[B] F) →
    (ψ : integralClosure (Polynomial D) L →+* AlgebraicClosure F) →
    (∀ x : integralClosure (Polynomial B) T,
      ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
        algebraMap F (AlgebraicClosure F) (φ x)) →
    (π : Fq[X]) → π.Monic → Irreducible π → π.natDegree = a * m →
    aeval (φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X))
      π = 0 →
    π ∈ Arithmetic.frobPrimes (Fq := Fq) K σ (a * m) := by
  classical
  intro B D L T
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
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
  intro φ ψ hψ π hmonic hirr hdegree hrootF
  refine twistEvaluation_mem_frobPrimes (Fq := Fq) p n K a hdvd σ Δ hΔD hΔK hord
    m hm hmod F hcard φ ψ hψ π hmonic hirr hdegree ?_
  rw [Polynomial.aeval_algebraMap_apply (AlgebraicClosure F), hrootF, map_zero]


set_option maxHeartbeats 4000000 in
/-- **T05c (prime in `frobPrimes`, minimal-polynomial form).** If the image of the
coordinate `X` under `φ` has minimal polynomial of degree `a * m` over `Fq`, then that minimal
polynomial lies in `frobPrimes K σ (a * m)`. -/
theorem twistEvaluation_minpoly_mem_frobPrimes (a : ℕ) (hdvd : a ∣ n)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hΔK : ∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K (σ x))
    (hord : orderOf Δ = n / a)
    (m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (F : Type*) [Field F] [Fintype F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcard : Fintype.card F = Fintype.card Fq ^ (a * m)) :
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
    letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
      ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
        (algebraMap Fq (Polynomial Fq))).toAlgebra
    letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
    (φ : integralClosure (Polynomial B) T →ₐ[B] F) →
    (ψ : integralClosure (Polynomial D) L →+* AlgebraicClosure F) →
    (∀ x : integralClosure (Polynomial B) T,
      ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
        algebraMap F (AlgebraicClosure F) (φ x)) →
    (hdegree : (minpoly Fq
      (φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X))).natDegree
        = a * m) →
    minpoly Fq
      (φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X)) ∈
        Arithmetic.frobPrimes (Fq := Fq) K σ (a * m) := by
  classical
  intro B D L T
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
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
  intro φ ψ hψ hdegree
  let x := φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X)
  have : Finite (IntermediateField Fq F) := inferInstance
  have hxalg : Algebra.IsAlgebraic Fq F := Field.isAlgebraic_of_finite_intermediateField Fq F
  have hxint : IsIntegral Fq x := isAlgebraic_iff_isIntegral.mp (hxalg.isAlgebraic x)
  have hroot : aeval x (minpoly Fq x) = 0 := minpoly.aeval Fq x
  have hdeg : (minpoly Fq x).natDegree = a * m := by simpa [x] using hdegree
  exact twistEvaluation_mem_frobPrimes_of_root (Fq := Fq) p n K a hdvd σ Δ hΔD hΔK hord
    m hm hmod F hcard φ ψ hψ (minpoly Fq x) (minpoly.monic hxint)
    (minpoly.irreducible hxint) hdeg hroot

end CarlitzAxSchanuel.Chebotarev

