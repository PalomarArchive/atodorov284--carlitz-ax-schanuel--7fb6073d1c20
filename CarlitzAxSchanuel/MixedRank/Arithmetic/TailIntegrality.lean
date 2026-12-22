module

public import CarlitzAxSchanuel.MixedRank.RankFactorial
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Integral-away Hasse coefficients of rank factorials

Factor criterion for `Drank r a'` at a degree-`N` prime `π` when `r * a' < N`.
-/

namespace CarlitzAxSchanuel

open Polynomial
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- A rank Frobenius exponent `q_r = |Fq|^r` is a power of the characteristic. -/
private theorem qRank_eq_charPow (r : ℕ) :
    ∃ d : ℕ, Nat.Prime (ringChar Fq) ∧
      qRank (Fq := Fq) r = ringChar Fq ^ d := by
  let p := ringChar Fq
  obtain ⟨d, hp, hcard⟩ := FiniteField.card Fq p
  refine ⟨d * r, hp, ?_⟩
  change (Fintype.card Fq) ^ r = (ringChar Fq) ^ (d * r)
  rw [hcard, pow_mul]

/-- In `Fq[X]`, raising a difference to the `q_r^i`-th power is Frobenius additivity. -/
private lemma pow_qRank_sub (r : ℕ) (A B : Fq[X]) (i : ℕ) :
    (A - B) ^ (qRank (Fq := Fq) r ^ i) =
      A ^ (qRank (Fq := Fq) r ^ i) - B ^ (qRank (Fq := Fq) r ^ i) := by
  obtain ⟨d, hp, hq⟩ := qRank_eq_charPow (Fq := Fq) r
  let p := ringChar Fq
  letI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Fq[X] p := by infer_instance
  have hexp : qRank (Fq := Fq) r ^ i = p ^ (d * i) := by
    rw [hq, ← pow_mul]
  rw [hexp, sub_pow_char_pow]

/-- Each factor of `Drank r a` is a Frobenius power of a Carlitz bracket of rank `r`. -/
private lemma Drank_factor_eq_pow (r a i : ℕ) (hi : i ≤ a) :
    (Polynomial.X ^ (qRank (Fq := Fq) r ^ a) -
        Polynomial.X ^ (qRank (Fq := Fq) r ^ i) : Fq[X]) =
      (Polynomial.X ^ (qRank (Fq := Fq) r ^ (a - i)) - Polynomial.X) ^
        (qRank (Fq := Fq) r ^ i) := by
  rw [pow_qRank_sub]
  have hpow : qRank (Fq := Fq) r ^ (a - i) * qRank (Fq := Fq) r ^ i =
      qRank (Fq := Fq) r ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [← pow_mul, hpow]

/-- A prime dividing a finite product divides one factor. -/
private lemma prime_dvd_finset_prod_aux {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → Fq[X]} {π : Fq[X]} (hi : Irreducible π)
    (h : π ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, π ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp at h
      exact absurd (isUnit_iff_dvd_one.mpr h) hi.not_isUnit
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at h
      rcases hi.prime.dvd_mul.mp h with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨i, his, hpi⟩ := ih hps
        exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

/-- For `0 < r` and `r * a' < N`, a monic irreducible `π` of degree `N` does not
divide `Drank r a'`. -/
theorem not_dvd_Drank_of_mul_lt (r a' N : ℕ) (hr : 0 < r) (hlt : r * a' < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    ¬ π ∣ Drank (Fq := Fq) r a' := by
  intro hdiv
  rw [Drank_eq_prod] at hdiv
  obtain ⟨i, hi_mem, hpi⟩ := prime_dvd_finset_prod_aux hi hdiv
  have hi_lt : i < a' := Finset.mem_range.mp hi_mem
  have hi_le : i ≤ a' := Nat.le_of_lt hi_lt
  have hfac := Drank_factor_eq_pow (Fq := Fq) r a' i hi_le
  rw [hfac] at hpi
  have hbr : π ∣ (Polynomial.X ^ (qRank (Fq := Fq) r ^ (a' - i)) - Polynomial.X : Fq[X]) :=
    hi.prime.dvd_of_dvd_pow hpi
  have hbr' : π ∣ Carlitz.bracket (Fq := Fq) (r * (a' - i)) := by
    have hqpow : qRank (Fq := Fq) r ^ (a' - i) =
        Fintype.card Fq ^ (r * (a' - i)) :=
      (pow_mul (Fintype.card Fq) r (a' - i)).symm
    rw [Carlitz.bracket]
    change π ∣ (Polynomial.X ^ (Fintype.card Fq ^ (r * (a' - i))) - Polynomial.X : Fq[X])
    rw [← hqpow]
    exact hbr
  have hmpos : 0 < r * (a' - i) := Nat.mul_pos hr (Nat.sub_pos_of_lt hi_lt)
  have hle : 1 ≤ r * (a' - i) := Nat.succ_le_of_lt hmpos
  have hdeg : π.natDegree ∣ r * (a' - i) :=
    (irreducible_dvd_bracket_iff (Fq := Fq) (r * (a' - i)) hle hm hi).mp hbr'
  rw [hd] at hdeg
  have hleN : N ≤ r * (a' - i) := Nat.le_of_dvd hmpos hdeg
  have hle_ra : r * (a' - i) ≤ r * a' := Nat.mul_le_mul_left r (Nat.sub_le a' i)
  omega

/-- Under `0 < r` and `r * a' < N`, `(DrankRat r a')⁻¹` is integral at `π`
in polynomial form. -/
theorem integralAtPoly_DrankRat_inv_of_mul_lt (r a' N : ℕ) (hr : 0 < r)
    (hlt : r * a' < N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) :
    IntegralAtPoly π (DrankRat (Fq := Fq) r a')⁻¹ := by
  refine ⟨1, Drank (Fq := Fq) r a', ?_, ?_⟩
  · exact not_dvd_Drank_of_mul_lt r a' N hr hlt hm hi hd
  · have hQ0 : Drank (Fq := Fq) r a' ≠ 0 := Drank_ne_zero r hr a'
    have hmapne : algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a') ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ0
    unfold DrankRat
    rw [mul_inv_cancel₀ hmapne, map_one]

/-- Under `0 < r` and `r * a' < N`, `(DrankRat r a')⁻¹` is integral away from a
degree-`N` prime `π`. -/
theorem integralAway_DrankRat_inv_of_mul_lt {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (r a' N : ℕ) (hr : 0 < r) (hlt : r * a' < N) {π : Fq[X]} (hm : π.Monic)
    (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAway (Fq := Fq) π
      (algebraMap (RatFunc Fq) K ((DrankRat (Fq := Fq) r a')⁻¹)) :=
  integralAway_of_integralAtPoly (Fq := Fq) _
    (integralAtPoly_DrankRat_inv_of_mul_lt r a' N hr hlt hm hi hd)

/-- Under `0 < r` and `r * a' < N`, `(DrankRat r a')⁻¹` is integral at every prime
`P` of `O_K` over a degree-`N` prime `π`; equivalently `DrankRat r a'` is a unit there. -/
theorem integralAt_DrankRat_inv_of_mul_lt {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra (Polynomial Fq) K] [IsScalarTower (Polynomial Fq) (RatFunc Fq) K]
    (r a' N : ℕ) (hr : 0 < r) (hlt : r * a' < N) {π : Fq[X]} (hm : π.Monic)
    (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure (Polynomial Fq) K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)) =
      Ideal.span {π}) :
    IntegralAt P (algebraMap (RatFunc Fq) K ((DrankRat (Fq := Fq) r a')⁻¹)) := by
  let Q : Polynomial Fq := Drank (Fq := Fq) r a'
  let b : integralClosure (Polynomial Fq) K :=
    algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K) Q
  refine ⟨1, b, ?_, ?_⟩
  · intro hb
    have hmem : Q ∈ P.comap (algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)) := hb
    rw [hPπ] at hmem
    exact not_dvd_Drank_of_mul_lt r a' N hr hlt hm hi hd (Ideal.mem_span_singleton.mp hmem)
  · have hQ0 : Q ≠ 0 := Drank_ne_zero r hr a'
    have hb_val : (b : K) = algebraMap (Polynomial Fq) K Q := rfl
    have hbK : (b : K) = algebraMap (RatFunc Fq) K (DrankRat (Fq := Fq) r a') := by
      rw [hb_val]
      rw [IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K Q]
      rfl
    change (b : K) * algebraMap (RatFunc Fq) K ((DrankRat (Fq := Fq) r a')⁻¹) = 1
    rw [hbK]
    have hDRrat_ne : DrankRat (Fq := Fq) r a' ≠ 0 := by
      unfold DrankRat
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ0
    have hDRne : algebraMap (RatFunc Fq) K (DrankRat (Fq := Fq) r a') ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (algebraMap (RatFunc Fq) K))).mpr hDRrat_ne
    rw [map_inv₀ (algebraMap (RatFunc Fq) K) (DrankRat (Fq := Fq) r a'), mul_inv_cancel₀ hDRne]

/-- Hasse coefficients `∂^{[b]} (DrankRat r a')⁻¹` for `r * a' < N` are integral
away from every degree-`N` prime `π`. -/
theorem integralAway_hasseDerivRat_DrankRat_inv_of_mul_lt {K : Type*} [Field K]
    [Algebra (RatFunc Fq) K] (r a' N b : ℕ) (hr : 0 < r) (hlt : r * a' < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAway (Fq := Fq) π
      (algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹)) := by
  classical
  let Q : Polynomial Fq := Drank (Fq := Fq) r a'
  let D : RatFunc Fq := DrankRat (Fq := Fq) r a'
  have hQ0 : Q ≠ 0 := Drank_ne_zero r hr a'
  have hD0 : D ≠ 0 := by
    dsimp only [D]
    unfold DrankRat
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ0
  obtain ⟨Npoly, hNpoly, -⟩ := exists_poly_hasseNumerator (Fq := Fq) b Q
  have hNpoly' : hasseNumerator (Fq := Fq) b D =
      algebraMap (Polynomial Fq) (RatFunc Fq) Npoly := by
    dsimp only [D]
    unfold DrankRat
    exact hNpoly
  have hyD : D ^ (b + 1) * hasseDerivRat (Fq := Fq) b D⁻¹ =
      algebraMap (Polynomial Fq) (RatFunc Fq) Npoly := by
    rw [hasseDerivRat_inv_eq_numerator_div (Fq := Fq) b D hD0, hNpoly']
    exact mul_div_cancel₀ _ (pow_ne_zero (b + 1) hD0)
  refine ⟨Q ^ (b + 1), ?_, ?_⟩
  · intro hdvd
    exact not_dvd_Drank_of_mul_lt r a' N hr hlt hm hi hd
      (hi.prime.dvd_of_dvd_pow hdvd)
  · let f : Polynomial Fq →+* K :=
      (algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
    letI : Algebra (Polynomial Fq) K := f.toAlgebra
    show IsIntegral (Polynomial Fq)
      (f (Q ^ (b + 1)) *
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹))
    have hDmap : f Q = algebraMap (RatFunc Fq) K D := by
      dsimp only [f, D]
      rfl
    have heq : f (Q ^ (b + 1)) *
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹) = f Npoly := by
      have hfQ : f (Q ^ (b + 1)) = algebraMap (RatFunc Fq) K (D ^ (b + 1)) := by
        rw [map_pow, hDmap, map_pow]
      rw [hfQ]
      simpa [f, map_mul, map_pow] using
        congrArg (algebraMap (RatFunc Fq) K) hyD
    rw [heq]
    exact isIntegral_algebraMap (R := Polynomial Fq) (A := K) (x := Npoly)

/-- If `r * a' < 2 * N` and `r ∤ N`, a monic irreducible `π` of degree
`N` does not divide `Drank r a'`. This is the inactive-rank companion. -/
theorem not_dvd_Drank_of_mul_lt_two_mul (r a' N : ℕ) (hr : 0 < r)
    (hlt : r * a' < 2 * N) (hnot : ¬ r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    ¬ π ∣ Drank (Fq := Fq) r a' := by
  intro hdiv
  rw [Drank_eq_prod] at hdiv
  obtain ⟨i, hi_mem, hpi⟩ := prime_dvd_finset_prod_aux hi hdiv
  have hi_lt : i < a' := Finset.mem_range.mp hi_mem
  have hi_le : i ≤ a' := Nat.le_of_lt hi_lt
  have hfac := Drank_factor_eq_pow (Fq := Fq) r a' i hi_le
  rw [hfac] at hpi
  have hbr : π ∣ (Polynomial.X ^ (qRank (Fq := Fq) r ^ (a' - i)) - Polynomial.X : Fq[X]) :=
    hi.prime.dvd_of_dvd_pow hpi
  have hbr' : π ∣ Carlitz.bracket (Fq := Fq) (r * (a' - i)) := by
    have hqpow : qRank (Fq := Fq) r ^ (a' - i) =
        Fintype.card Fq ^ (r * (a' - i)) :=
      (pow_mul (Fintype.card Fq) r (a' - i)).symm
    rw [Carlitz.bracket]
    change π ∣ (Polynomial.X ^ (Fintype.card Fq ^ (r * (a' - i))) - Polynomial.X : Fq[X])
    rw [← hqpow]
    exact hbr
  have hmpos : 0 < r * (a' - i) := Nat.mul_pos hr (Nat.sub_pos_of_lt hi_lt)
  have hle : 1 ≤ r * (a' - i) := Nat.succ_le_of_lt hmpos
  have hdeg : π.natDegree ∣ r * (a' - i) :=
    (irreducible_dvd_bracket_iff (Fq := Fq) (r * (a' - i)) hle hm hi).mp hbr'
  rw [hd] at hdeg
  have hNpos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := by omega
    apply hnot
    rw [hN0']
    exact dvd_zero r
  obtain ⟨k, hk⟩ := hdeg
  have hle2 : r * (a' - i) ≤ r * a' := Nat.mul_le_mul_left r (Nat.sub_le a' i)
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, mul_zero] at hk
      omega
    · exact hpos
  have hklt : k < 2 := by
    by_contra hge
    have h2 : 2 ≤ k := by omega
    have hle3 : N * 2 ≤ N * k := Nat.mul_le_mul_left N h2
    omega
  have hk1 : k = 1 := by omega
  have hr_dvd : r ∣ N := by
    have hdivr : r ∣ r * (a' - i) := Nat.dvd_mul_right r (a' - i)
    rw [hk, hk1, mul_one] at hdivr
    exact hdivr
  exact hnot hr_dvd

/-- Under `r * a' < 2 * N` and `r ∤ N`, Hasse coefficients
`∂^{[b]} (DrankRat r a')⁻¹` are integral away from every degree-`N` prime `π`. -/
theorem integralAway_hasseDerivRat_DrankRat_inv_of_not_dvd {K : Type*} [Field K]
    [Algebra (RatFunc Fq) K] (r a' N b : ℕ) (hr : 0 < r)
    (hlt : r * a' < 2 * N) (hnot : ¬ r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAway (Fq := Fq) π
      (algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹)) := by
  classical
  let Q : Polynomial Fq := Drank (Fq := Fq) r a'
  let D : RatFunc Fq := DrankRat (Fq := Fq) r a'
  have hQ0 : Q ≠ 0 := Drank_ne_zero r hr a'
  have hD0 : D ≠ 0 := by
    dsimp only [D]
    unfold DrankRat
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ0
  obtain ⟨Npoly, hNpoly, -⟩ := exists_poly_hasseNumerator (Fq := Fq) b Q
  have hNpoly' : hasseNumerator (Fq := Fq) b D =
      algebraMap (Polynomial Fq) (RatFunc Fq) Npoly := by
    dsimp only [D]
    unfold DrankRat
    exact hNpoly
  have hyD : D ^ (b + 1) * hasseDerivRat (Fq := Fq) b D⁻¹ =
      algebraMap (Polynomial Fq) (RatFunc Fq) Npoly := by
    rw [hasseDerivRat_inv_eq_numerator_div (Fq := Fq) b D hD0, hNpoly']
    exact mul_div_cancel₀ _ (pow_ne_zero (b + 1) hD0)
  refine ⟨Q ^ (b + 1), ?_, ?_⟩
  · intro hdvd
    exact not_dvd_Drank_of_mul_lt_two_mul r a' N hr hlt hnot hm hi hd
      (hi.prime.dvd_of_dvd_pow hdvd)
  · let f : Polynomial Fq →+* K :=
      (algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
    letI : Algebra (Polynomial Fq) K := f.toAlgebra
    show IsIntegral (Polynomial Fq)
      (f (Q ^ (b + 1)) *
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹))
    have hDmap : f Q = algebraMap (RatFunc Fq) K D := by
      dsimp only [f, D]
      rfl
    have heq : f (Q ^ (b + 1)) *
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r a')⁻¹) = f Npoly := by
      have hfQ : f (Q ^ (b + 1)) = algebraMap (RatFunc Fq) K (D ^ (b + 1)) := by
        rw [map_pow, hDmap, map_pow]
      rw [hfQ]
      simpa [f, map_mul, map_pow] using
        congrArg (algebraMap (RatFunc Fq) K) hyD
    rw [heq]
    exact isIntegral_algebraMap (R := Polynomial Fq) (A := K) (x := Npoly)


end CarlitzAxSchanuel
