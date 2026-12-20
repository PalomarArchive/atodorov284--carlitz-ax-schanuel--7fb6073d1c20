module

public import CarlitzAxSchanuel.Chebotarev.TwistPlaceExtraction

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology IntermediateField

universe u

variable {Fq : Type u} [Field Fq] [Fintype Fq]

/-- **I01a fixed automorphism.** For a finite Galois extension `K / 𝔽_q(θ)` and a fixed
automorphism `σ`, the twist, the zeta three-quarter count, and the place extraction give
cofinal Chebotarev counts at degrees `a * (1 + order(σ) * j)`. -/
theorem frobeniusCountCofinal_of_fixedTwist
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) :
    Arithmetic.FrobeniusCountCofinal σ := by
  classical
  obtain ⟨a, ha, hcompat, hdiv⟩ :=
    exists_positive_compatible_degree (Fq := Fq) (K := K) σ
  haveI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hΔK, hΔD, _hpow, hordσ⟩ :=
    exists_compatible_lift_twistFixedData (Fq := Fq) p K σ ha hcompat
  have hdvd : a ∣ a * orderOf σ := dvd_mul_right a (orderOf σ)
  have hord : orderOf Δ = (a * orderOf σ) / a := by
    rw [hordσ, Nat.mul_div_cancel_left _ ha]
  have hr : 0 < (a * orderOf σ) / a := by
    rw [Nat.mul_div_cancel_left _ ha]
    exact orderOf_pos σ
  let deg : ℕ := Module.finrank
    (algebraicClosure Fq (twistFixedField (Fq := Fq) p (a * orderOf σ) K Δ))⟮
      fixedFieldTheta (Fq := Fq) p (a * orderOf σ) K Δ⟯
    (twistFixedField (Fq := Fq) p (a * orderOf σ) K Δ)
  have hdegpos : 0 < deg := by
    dsimp [deg]
    haveI : FiniteDimensional
        (algebraicClosure Fq (twistFixedField (Fq := Fq) p (a * orderOf σ) K Δ))⟮
          fixedFieldTheta (Fq := Fq) p (a * orderOf σ) K Δ⟯
        (twistFixedField (Fq := Fq) p (a * orderOf σ) K Δ) :=
      (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p (a * orderOf σ) K Δ).finiteDimensional_adjoin
        (fixedFieldTheta_transcendental (Fq := Fq) p (a * orderOf σ) K Δ)
    exact Module.finrank_pos
  have hdegRpos : (0 : ℝ) < (deg : ℝ) := by exact_mod_cast hdegpos
  let c : ℝ := 1 / (8 * (deg : ℝ))
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq))
  obtain ⟨N₁, hN₁⟩ := eventually_mul_half_degree_pow_le
    ((Fintype.card Fq : ℝ)) (deg : ℝ) (1 / 8) hq1 (by norm_num)
  refine ⟨c, hcpos, fun N₀ => ?_⟩
  let j₀ : ℕ := max N₀ N₁
  obtain ⟨j, hj, ⟨data⟩⟩ :=
    exists_cofinal_twistPlaceData (Fq := Fq) p (a * orderOf σ) K Δ
      ((a * orderOf σ) / a) hr j₀
  let m : ℕ := 1 + ((a * orderOf σ) / a) * j
  have hmpos : 0 < m := by dsimp [m]; omega
  have hmod : m ≡ 1 [MOD (a * orderOf σ) / a] := by
    dsimp [m]
    rw [mul_comm ((a * orderOf σ) / a) j]
    change (1 + j * ((a * orderOf σ) / a)) % ((a * orderOf σ) / a) =
      1 % ((a * orderOf σ) / a)
    rw [Nat.add_mul_mod_self_right]
  have hmj : m = 1 + ((a * orderOf σ) / a) * j := rfl
  have ha1 : 1 ≤ a := ha
  have hm_ge_j : j + 1 ≤ m := by
    dsimp [m]
    have hle : j ≤ ((a * orderOf σ) / a) * j := Nat.le_mul_of_pos_left j hr
    omega
  have hm_le_N : m ≤ a * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ a * m := Nat.mul_le_mul_right m ha1
  have hjN : j ≤ a * m := le_trans (Nat.le_succ j |>.trans hm_ge_j) hm_le_N
  have hj' : max N₀ N₁ ≤ j := by dsimp [j₀] at hj; exact hj
  have hNmax : max N₀ N₁ ≤ a * m := le_trans hj' hjN
  have hN0 : N₀ ≤ a * m := le_trans (le_max_left _ _) hNmax
  have hN1 : N₁ ≤ a * m := le_trans (le_max_right _ _) hNmax
  have hLarge : (deg : ℝ) * (((a * m) / 2 : ℕ) : ℝ) *
      ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) ≤
      ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 := by
    calc
      (deg : ℝ) * (((a * m) / 2 : ℕ) : ℝ) *
          ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) ≤
          (1 / 8 : ℝ) * (Fintype.card Fq : ℝ) ^ (a * m) := hN₁ (a * m) hN1
      _ = ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 := by ring
  have hbound := prime_count_lower_of_twistPlaceData
    (Fq := Fq) p (a * orderOf σ) K a hdvd hdiv σ Δ hΔD hΔK hord
    j m hmpos hmod hmj data deg rfl hLarge
  refine ⟨a * m, hN0, ?_⟩
  have heq : c * (Fintype.card Fq : ℝ) ^ (a * m) / ((a * m : ℕ) : ℝ) =
      ((Fintype.card Fq : ℝ) ^ (a * m)) /
        (8 * (deg : ℝ) * ((a * m : ℕ) : ℝ)) := by
    dsimp [c]
    have hdeg_ne : (deg : ℝ) ≠ 0 := hdegRpos.ne'
    have hNne : ((a * m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos ha hmpos).ne'
    field_simp [hdeg_ne, hNne]
  rw [heq]
  exact hbound

/-- **I01a-2 (all finite Galois extensions).** Every finite Galois extension of `𝔽_q(θ)`
and every automorphism satisfies cofinal Chebotarev counts. -/
theorem frobeniusCountCofinalAll (Fq : Type u) [Field Fq] [Fintype Fq] :
    Arithmetic.FrobeniusCountCofinalAll Fq := by
  intro K _ _ _ _ _ _ σ
  letI : Algebra Fq K :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p := ringChar Fq
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP Fq p := ringChar.charP Fq
  let K' := ULift.{u} K
  let e : K' ≃ₐ[RatFunc Fq] K := ULift.algEquiv
  haveI : FiniteDimensional (RatFunc Fq) K' :=
    Module.Finite.equiv e.symm.toLinearEquiv
  haveI : IsGalois (RatFunc Fq) K' := IsGalois.of_algEquiv e.symm
  let σ' : K' ≃ₐ[RatFunc Fq] K' := (e.trans σ).trans e.symm
  obtain ⟨c, hc, hbound⟩ :=
    frobeniusCountCofinal_of_fixedTwist (Fq := Fq) (K := K') p σ'
  refine ⟨c, hc, fun N₀ => ?_⟩
  obtain ⟨N, hN, hcount⟩ := hbound N₀
  refine ⟨N, hN, ?_⟩
  have hconj : (e.symm.trans σ').trans e = σ := by
    ext x
    simp [σ', AlgEquiv.trans_apply]
  have hprimes : Arithmetic.frobPrimes (Fq := Fq) K σ N = Arithmetic.frobPrimes (Fq := Fq) K' σ' N := by
    rw [← hconj]
    exact Arithmetic.frobPrimes_algEquiv (Fq := Fq) e σ' N
  rwa [hprimes]

end CarlitzAxSchanuel.Chebotarev
