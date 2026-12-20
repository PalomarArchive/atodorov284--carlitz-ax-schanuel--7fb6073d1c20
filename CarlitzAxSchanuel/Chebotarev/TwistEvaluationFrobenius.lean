module

public import CarlitzAxSchanuel.Chebotarev.TwistDeltaAction
public import CarlitzAxSchanuel.Chebotarev.TwistIntegralClosureExtension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 12000000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

lemma pow_pow_mul_of_pow_eq' {Ω : Type*} [Field Ω] {q c : ℕ} {x : Ω}
    (h : x ^ (q ^ c) = x) (r : ℕ) : x ^ (q ^ (c * r)) = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

lemma pow_card_pow_eq_of_fixed {Ω : Type*} [Field Ω] {q n a m : ℕ}
    (hm : 0 < m) (hdvd : n ∣ a * (m - 1)) {x : Ω} (hx : x ^ (q ^ n) = x) :
    x ^ (q ^ (a * m)) = x ^ (q ^ a) := by
  obtain ⟨k, hk⟩ := hdvd
  have hm_eq : a * m = a + n * k := by
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
    calc
      a * m = a * (m - 1 + 1) := by rw [hm1]
      _ = a * (m - 1) + a := by ring
      _ = n * k + a := by rw [hk]
      _ = a + n * k := by omega
  rw [hm_eq, pow_add, pow_mul]
  have hz : (x ^ (q ^ a)) ^ (q ^ n) = x ^ (q ^ a) := by
    rw [← pow_mul]
    rw [mul_comm (q ^ a) (q ^ n), pow_mul, hx]
  exact pow_pow_mul_of_pow_eq' hz k

lemma add_pow_cardPow_of_card_eq_pow {Ω : Type*} [Field Ω]
    [CharP Ω p] {q f : ℕ} (hq : q = p ^ f) (x y : Ω) (N : ℕ) :
    (x + y) ^ (q ^ N) = x ^ (q ^ N) + y ^ (q ^ N) := by
  rw [hq, ← pow_mul, add_pow_char_pow]

set_option maxHeartbeats 12000000 in
/-- **T05b.** An evaluation of `O_T` into the finite field `F` of `q^(am)` elements extends to
`O_L` and intertwines the lifted automorphism `Δ` with the arithmetic `q^(am)`-Frobenius on
`L` whenever `m ≡ 1 (mod n / a)`. -/
theorem twistExtendedEvaluation_intertwines_delta (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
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
    (φ : integralClosure (Polynomial B) T →ₐ[B] F) →
    (ψ : integralClosure (Polynomial D) L →+* AlgebraicClosure F) →
    (∀ x : integralClosure (Polynomial B) T,
      ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
          (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
        algebraMap F (AlgebraicClosure F) (φ x)) →
    ∀ y : integralClosure (Polynomial D) L,
      ψ (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD y) =
        (ψ y) ^ (Fintype.card Fq ^ (a * m)) := by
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
  intro φ ψ hψ y
  let Ω := AlgebraicClosure F
  let O_T := integralClosure (Polynomial B) T
  let O_L := integralClosure (Polynomial D) L
  let P := twistIntegralClosureProductMap (Fq := Fq) p n K a Δ hΔD
  -- Characteristic and cardinality data.
  haveI hCharF : CharP F p :=
    charP_of_injective_algebraMap (algebraMap B F).injective p
  haveI hCharΩ : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap F Ω).injective p
  obtain ⟨f, hfprime, hfcard⟩ := FiniteField.card Fq p
  have hfcard' : Fintype.card Fq = p ^ (f : ℕ) := hfcard
  haveI : Fintype D := Fintype.ofFinite D
  have hcardD : Fintype.card D = Fintype.card Fq ^ n := by
    rw [Fintype.card_eq_nat_card, card_twistConstants (Fq := Fq) p n]
  -- The exponent relation from `m ≡ 1 (mod n / a)`.
  have ha_pos : 0 < a :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_eq : n = a * (n / a) := (Nat.mul_div_cancel' hdvd).symm
  have hm1 : 1 ≤ m := by omega
  have hdvd_m1 : n / a ∣ m - 1 :=
    (Nat.modEq_iff_dvd' hm1).mp hmod.symm
  have hn_dvd : n ∣ a * (m - 1) := by
    obtain ⟨k, hk⟩ := hdvd_m1
    refine ⟨k, ?_⟩
    rw [hk, ← Nat.mul_assoc, ← hn_eq]
  -- The constant embedding induced by ψ.
  let χ : D →+* Ω := ψ.comp (algebraMap D O_L)
  have hχ_fixed (d : D) : (χ d) ^ (Fintype.card Fq ^ n) = χ d := by
    rw [← map_pow]
    have hd : d ^ (Fintype.card Fq ^ n) = d := by
      rw [← hcardD]
      exact FiniteField.pow_card d
    rw [hd]
  have hχ_frob (d : D) : χ (twistFrobeniusConstants (Fq := Fq) p n a d) =
      (χ d) ^ (Fintype.card Fq ^ (a * m)) := by
    rw [twistFrobeniusConstants_apply, map_pow]
    exact (pow_card_pow_eq_of_fixed hm hn_dvd (hχ_fixed d)).symm
  -- The image of `O_T` lies in `F`, hence is fixed by the `q^(am)`-Frobenius.
  have hφ_fixed (x : O_T) :
      (algebraMap F Ω (φ x)) ^ (Fintype.card Fq ^ (a * m)) =
        algebraMap F Ω (φ x) := by
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  -- Compatibility of `ψ` with the product map on pure tensors.
  have hψP (x : O_T) (d : D) :
      ψ (P (x ⊗ₜ[B] d)) =
        algebraMap F Ω (φ x) * χ d := by
    rw [show P (x ⊗ₜ[B] d) = integralClosureMap
        (B := B) (D := D) (T := T) (L := L)
        (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x *
        integralClosureConstMap (B := B) (D := D) (L := L) d from
      twistIntegralClosureProductMap_tmul (Fq := Fq) p n K a Δ hΔD x d]
    rw [map_mul]
    congr 1
    exact hψ x
  -- The action of `Δ` on pure tensors via the product map.
  have hΔP (x : O_T) (d : D) :
      twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD (P (x ⊗ₜ[B] d)) =
        P (x ⊗ₜ[B] twistFrobeniusConstants (Fq := Fq) p n a d) := by
    have h := congrArg (fun g : O_T ⊗[B] D →ₐ[B] O_L => g (x ⊗ₜ[B] d))
      (twistIntegralClosureProductMap_tensorFrobenius (Fq := Fq) p n K a Δ hΔD)
    change P (twistTensorFrobeniusAlgEquiv (Fq := Fq) p n K a Δ hΔD (x ⊗ₜ[B] d)) =
        twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD (P (x ⊗ₜ[B] d)) at h
    rw [twistTensorFrobeniusAlgEquiv_tmul (Fq := Fq) p n K a Δ hΔD x d] at h
    exact h.symm
  -- The intertwining on all pure tensors.
  have hpure (x : O_T) (d : D) :
      ψ (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD
          (P (x ⊗ₜ[B] d))) =
        (ψ (P (x ⊗ₜ[B] d))) ^ (Fintype.card Fq ^ (a * m)) := by
    rw [hΔP x d, hψP x (twistFrobeniusConstants (Fq := Fq) p n a d), hψP x d,
      mul_pow, hφ_fixed x, hχ_frob d]
  -- Extend from pure tensors to the whole tensor product.
  have hall : ∀ u : O_T ⊗[B] D,
      ψ (twistDeltaIntegralClosureAlgEquiv (Fq := Fq) p n K a Δ hΔD (P u)) =
        (ψ (P u)) ^ (Fintype.card Fq ^ (a * m)) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x d => exact hpure x d
    | add u v hu hv =>
      rw [map_add, map_add, map_add, map_add, hu, hv]
      rw [add_pow_cardPow_of_card_eq_pow (p := p)
        (Ω := Ω) (q := Fintype.card Fq) (f := (f : ℕ)) hfcard']
  -- Use surjectivity of the product map to cover all of `O_L`.
  obtain ⟨u, rfl⟩ :=
    twistIntegralClosureProductMap_surjective (Fq := Fq) p n K a hdvd Δ hΔD hord y
  exact hall u

end CarlitzAxSchanuel.Chebotarev
