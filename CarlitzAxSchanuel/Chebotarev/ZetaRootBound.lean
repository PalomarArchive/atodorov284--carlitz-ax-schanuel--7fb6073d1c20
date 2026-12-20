module

public import CarlitzAxSchanuel.Chebotarev.ZetaBaseChange
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Bound on reciprocal roots of the curve zeta function -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry PowerSeries Filter

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Every place of degree `d` contributes a distinct effective divisor of degree `d`. -/
lemma placeCount_le_effectiveDivisorCount (hF : IsFunctionField k F) [Finite k] (d : ℕ) :
    placeCount (k := k) (F := F) d ≤ effectiveDivisorCount k F d := by
  classical
  let f : {P : Place k F // P.degree = d} → {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D = (d : ℤ)} :=
    fun P => ⟨WeilDivisor.ofPoint P.1, by
      refine ⟨?_, ?_⟩
      · rw [WeilDivisor.nonneg_iff]
        intro Q
        by_cases hQ : Q = P.1
        · subst hQ
          simp
        · rw [WeilDivisor.coeff_ofPoint_of_ne (x := P.1) (y := Q) hQ]
      · rw [Divisor.degree_ofPoint, P.2]⟩
  have hf : Function.Injective f := by
    intro P Q h
    exact Subtype.ext (WeilDivisor.ofPoint_injective (congrArg Subtype.val h))
  have hfinD : Finite {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D = (d : ℤ)} := by
    have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (d : ℤ)}.Finite :=
      (Divisor.finite_setOf_nonneg_degree_le hF d).subset (by
        intro D hD
        exact ⟨hD.1, le_of_eq hD.2⟩)
    exact hset.to_subtype
  rw [placeCount, effectiveDivisorCount_def, Set.ncard_ofPred, Set.ncard_ofPred]
  exact Nat.card_le_card_of_injective f hf

/-- The number of effective divisors of degree `d` grows at most polynomially times `Q^d`. -/
lemma effectiveDivisorCount_le_poly (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℕ, ∀ d : ℕ,
      effectiveDivisorCount k F d ≤ C * (d + 1) * Nat.card k ^ d := by
  classical
  obtain ⟨C0, hC0⟩ := exists_forall_effectiveDivisorCount_eq (k := k) (F := F) hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := le_of_lt (Finite.one_lt_card (α := k))
  let N := (max C0 0).toNat
  have hNcast : (N : ℤ) = max C0 0 := Int.toNat_of_nonneg (le_max_right C0 0)
  have hN : C0 ≤ (N : ℤ) := by
    rw [hNcast]
    exact le_max_left C0 0
  let small := ∑ d ∈ Finset.range N, effectiveDivisorCount k F d
  let C := Divisor.classNumber hF + small + 1
  refine ⟨C, fun d => ?_⟩
  by_cases hdN : d < N
  · have hmem : d ∈ Finset.range N := Finset.mem_range.mpr hdN
    have hleSmall : effectiveDivisorCount k F d ≤ small :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
    have hleC : effectiveDivisorCount k F d ≤ C := by
      dsimp [C]
      omega
    have hprod : 0 < (d + 1) * Q ^ d :=
      Nat.mul_pos (Nat.succ_pos d) (pow_pos (by omega) d)
    calc effectiveDivisorCount k F d ≤ C := hleC
      _ ≤ C * ((d + 1) * Q ^ d) := Nat.le_mul_of_pos_right C hprod
      _ = C * (d + 1) * Q ^ d := by ring
  · have hd : N ≤ d := Nat.le_of_not_gt hdN
    have hge : C0 ≤ (d : ℤ) := by
      have : (N : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      exact le_trans hN this
    rw [hC0 d hge]
    split_ifs with hdiv
    · have hsum : (∑ i ∈ Finset.range (d + 1 - genus k F), Q ^ i) ≤
          (d + 1) * Q ^ d := by
        have hr : d + 1 - genus k F ≤ d + 1 := Nat.sub_le _ _
        calc ∑ i ∈ Finset.range (d + 1 - genus k F), Q ^ i
            ≤ ∑ i ∈ Finset.range (d + 1 - genus k F), Q ^ d := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt : i < d + 1 - genus k F := Finset.mem_range.mp hi
              have hid : i ≤ d := by omega
              exact Nat.pow_le_pow_right hQ1 hid
          _ = (d + 1 - genus k F) * Q ^ d := by simp
          _ ≤ (d + 1) * Q ^ d := Nat.mul_le_mul_right _ hr
      have hleC : Divisor.classNumber hF ≤ C := by
        dsimp [C]
        omega
      calc Divisor.classNumber hF *
            ∑ i ∈ Finset.range (d + 1 - genus k F), Q ^ i
          ≤ Divisor.classNumber hF * ((d + 1) * Q ^ d) :=
            Nat.mul_le_mul_left _ hsum
        _ = (Divisor.classNumber hF * (d + 1)) * Q ^ d := by ring
        _ ≤ (C * (d + 1)) * Q ^ d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hleC)
        _ = C * (d + 1) * Q ^ d := by ring
    · exact Nat.zero_le _

/-- The logarithmic derivative coefficients grow at most polynomially times `Q^m`. -/
lemma logDerivCoeffNat_le_poly (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℕ, ∀ m : ℕ,
      logDerivCoeffNat (k := k) (F := F) m ≤
        C * (m + 1) ^ 3 * Nat.card k ^ m := by
  classical
  obtain ⟨C0, hC0⟩ := effectiveDivisorCount_le_poly hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := le_of_lt (Finite.one_lt_card (α := k))
  refine ⟨C0, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logDerivCoeffNat, Nat.divisors_zero]
  · have hcard : m.divisors.card ≤ m + 1 := by
      have hsub : m.divisors ⊆ Finset.Icc 1 m := by
        intro d hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hterm : ∀ d ∈ m.divisors,
        d * placeCount (k := k) (F := F) d ≤ C0 * (m + 1) ^ 2 * Q ^ m := by
      intro d hd
      have hdiv : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ m := Nat.le_of_dvd hm hdiv
      have hd1 : d + 1 ≤ m + 1 := Nat.succ_le_succ hdle
      have hQd : Q ^ d ≤ Q ^ m := Nat.pow_le_pow_right hQ1 hdle
      have hpc := placeCount_le_effectiveDivisorCount hF d
      have hpoly := hC0 d
      calc d * placeCount (k := k) (F := F) d
          ≤ d * effectiveDivisorCount k F d := Nat.mul_le_mul_left d hpc
        _ ≤ d * (C0 * (d + 1) * Q ^ d) := Nat.mul_le_mul_left d hpoly
        _ ≤ d * (C0 * (m + 1) * Q ^ m) := by
            refine Nat.mul_le_mul_left d ?_
            calc C0 * (d + 1) * Q ^ d = C0 * ((d + 1) * Q ^ d) := by ring
              _ ≤ C0 * ((m + 1) * Q ^ m) :=
                  Nat.mul_le_mul_left C0 (Nat.mul_le_mul hd1 hQd)
              _ = C0 * (m + 1) * Q ^ m := by ring
        _ ≤ (m + 1) * (C0 * (m + 1) * Q ^ m) :=
            Nat.mul_le_mul_right _ (le_trans hdle (Nat.le_succ m))
        _ = C0 * (m + 1) ^ 2 * Q ^ m := by ring
    calc logDerivCoeffNat (k := k) (F := F) m
        = ∑ d ∈ m.divisors, d * placeCount (k := k) (F := F) d := rfl
      _ ≤ ∑ d ∈ m.divisors, C0 * (m + 1) ^ 2 * Q ^ m :=
          Finset.sum_le_sum hterm
      _ = m.divisors.card * (C0 * (m + 1) ^ 2 * Q ^ m) := by simp
      _ ≤ (m + 1) * (C0 * (m + 1) ^ 2 * Q ^ m) :=
          Nat.mul_le_mul_right _ hcard
      _ = C0 * (m + 1) ^ 3 * Q ^ m := by ring

lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hpow_le : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := by ring
  have hu : (fun n : ℕ => ((((n + 1) ^ k : ℕ)) : ℝ)) =O[atTop]
      (fun n : ℕ => (((n ^ k : ℕ)) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ k) ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩] with n hn
    simp only [Real.norm_eq_abs]
    rw [show (((n + 1) ^ k : ℕ) : ℝ) = ((n : ℝ) + 1) ^ k by push_cast; ring,
      show (((n ^ k : ℕ) : ℝ)) = (n : ℝ) ^ k by push_cast; rfl]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simpa [mul_comm] using hpow_le n hn
  have hnormSum := summable_norm_mul_geometric_of_norm_lt_one (k := k) (r := r) hnorm hu
  refine hnormSum.congr fun n => ?_
  rw [show (((n + 1) ^ k : ℕ) : ℝ) = ((n : ℝ) + 1) ^ k by push_cast; ring]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k by positivity), abs_of_nonneg (pow_nonneg hr0 n)]

lemma summable_norm_of_poly_bound (a : ℕ → ℕ) (C k Q : ℕ) (hQ : 0 < Q) (z : ℂ)
    (hz : ‖z‖ < (Q : ℝ)⁻¹)
    (ha : ∀ n : ℕ, a n ≤ C * (n + 1) ^ k * Q ^ n) :
    Summable (fun n : ℕ => ‖(a n : ℂ) * z ^ n‖) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hs0 : 0 ≤ (Q : ℝ) * ‖z‖ := mul_nonneg (Nat.cast_nonneg Q) hr0
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hs : (Q : ℝ) * ‖z‖ < 1 := by
    calc (Q : ℝ) * ‖z‖ < (Q : ℝ) * (Q : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hz hQpos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hQpos)
  have hsum := summable_succ_pow_mul_geometric k hs0 hs
  have hmaj : Summable (fun n : ℕ =>
      (C : ℝ) * (((n : ℝ) + 1) ^ k * ((Q : ℝ) * ‖z‖) ^ n)) :=
    hsum.mul_left (C : ℝ)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hmaj
  have hR : (a n : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n := by
    have h := ha n
    exact_mod_cast h
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  calc (a n : ℝ) * ‖z‖ ^ n
      ≤ ((C : ℝ) * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right hR (pow_nonneg hr0 n)
    _ = (C : ℝ) * (((n : ℝ) + 1) ^ k * ((Q : ℝ) * ‖z‖) ^ n) := by
        rw [mul_pow]
        ring

lemma summable_norm_of_real_bound (f : ℕ → ℂ) (C : ℝ) (k Q : ℕ) (hQ : 0 < Q)
    (z : ℂ) (hz : ‖z‖ < (Q : ℝ)⁻¹)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) :
    Summable (fun n : ℕ => ‖f n * z ^ n‖) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hs0 : 0 ≤ (Q : ℝ) * ‖z‖ := mul_nonneg (Nat.cast_nonneg Q) hr0
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hs : (Q : ℝ) * ‖z‖ < 1 := by
    calc (Q : ℝ) * ‖z‖ < (Q : ℝ) * (Q : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hz hQpos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hQpos)
  have hsum := summable_succ_pow_mul_geometric k hs0 hs
  have hmaj : Summable (fun n : ℕ =>
      C * (((n : ℝ) + 1) ^ k * ((Q : ℝ) * ‖z‖) ^ n)) :=
    hsum.mul_left C
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hmaj
  rw [norm_mul, norm_pow]
  calc ‖f n‖ * ‖z‖ ^ n
      ≤ (C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hf n) (pow_nonneg hr0 n)
    _ = C * (((n : ℝ) + 1) ^ k * ((Q : ℝ) * ‖z‖) ^ n) := by
        rw [mul_pow]
        ring

lemma hasDerivAt_tsum_powerSeries (f : ℕ → ℂ) (C : ℝ) (k Q : ℕ) (hQ : 0 < Q)
    (hC0 : 0 ≤ C)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n)
    (z : ℂ) (hz : ‖z‖ < (Q : ℝ)⁻¹) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, f n * w ^ n)
      (∑' n : ℕ, f (n + 1) * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨R, hzR, hRQ⟩ := exists_between hz
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  let t : Set ℂ := Metric.ball 0 R
  have htopen : IsOpen t := Metric.isOpen_ball
  have htconn : IsPreconnected t := (convex_ball (0 : ℂ) R).isPreconnected
  have hzmem : z ∈ t := Metric.mem_ball.mpr (by simpa [dist_zero_right] using hzR)
  let s : ℝ := (Q : ℝ) * R
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg Q) hRpos.le
  have hs1 : s < 1 := by
    calc (Q : ℝ) * R < (Q : ℝ) * (Q : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hRQ hQpos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hQpos)
  let u : ℕ → ℝ := fun n => (C / R) * (((n : ℝ) + 1) ^ (k + 1) * s ^ n)
  have huSumm : Summable u :=
    (summable_succ_pow_mul_geometric (k + 1) hs0 hs1).mul_left (C / R)
  have hg0 : Summable (fun n : ℕ => f n * z ^ n) := by
    exact (summable_norm_of_real_bound f C k Q hQ z hz hf).of_norm
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ t →
      ‖f n * ((n : ℂ) * w ^ (n - 1))‖ ≤ u n := by
    intro n w hw
    have hwR : ‖w‖ < R := by
      simpa [t, Metric.mem_ball, dist_zero_right] using hw
    have hwR0 : 0 ≤ ‖w‖ := norm_nonneg w
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, zero_mul, norm_zero]
      have hCpos : 0 ≤ C / R := div_nonneg hC0 hRpos.le
      exact mul_nonneg hCpos (by positivity)
    · have hle : ‖w‖ ^ (n - 1) ≤ R ^ (n - 1) :=
        pow_le_pow_left₀ hwR0 hwR.le _
      have hwf := hf n
      have hnn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hb_nonneg : 0 ≤ C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n :=
        mul_nonneg (mul_nonneg hC0 (pow_nonneg (by positivity) k))
          (pow_nonneg (Nat.cast_nonneg Q) n)
      have hstep1 : ‖f n‖ * (n : ℝ) ≤
          (C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) * ((n : ℝ) + 1) :=
        mul_le_mul hwf hnn (Nat.cast_nonneg n) hb_nonneg
      have hstep2 : ‖f n‖ * (n : ℝ) * ‖w‖ ^ (n - 1) ≤
          (C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) *
            ((n : ℝ) + 1) * R ^ (n - 1) :=
        mul_le_mul hstep1 hle (pow_nonneg hwR0 _)
          (mul_nonneg hb_nonneg (by positivity))
      calc ‖f n * ((n : ℂ) * w ^ (n - 1))‖
          = ‖f n‖ * (n : ℝ) * ‖w‖ ^ (n - 1) := by
            simp only [norm_mul, Complex.norm_natCast, norm_pow]
            ring
        _ ≤ (C * ((n : ℝ) + 1) ^ k * (Q : ℝ) ^ n) *
              ((n : ℝ) + 1) * R ^ (n - 1) := hstep2
        _ = u n := by
            have hRne : R ≠ 0 := ne_of_gt hRpos
            have hpowk : ((n : ℝ) + 1) ^ (k + 1) =
                ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) := pow_succ _ _
            simp only [u, s]
            rw [mul_pow, hpowk]
            have hpowR : R ^ n = R * R ^ (n - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hn]
            rw [hpowR]
            field_simp [hRne]
  have hmain : HasDerivAt (fun w : ℂ => ∑' n : ℕ, f n * w ^ n)
      (∑' n : ℕ, f n * ((n : ℂ) * z ^ (n - 1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => f n * w ^ n)
      (g' := fun (n : ℕ) (w : ℂ) => f n * ((n : ℂ) * w ^ (n - 1)))
      (u := u) huSumm htopen htconn ?_ ?_ hzmem hg0 hzmem
    · intro n w hw
      have hpow : HasDerivAt (fun x : ℂ => x ^ n) ((n : ℂ) * w ^ (n - 1)) w := by
        simpa using hasDerivAt_pow (n : ℕ) w
      exact hpow.const_mul (f n)
    · intro n w hw
      exact hbound n w hw
  have hderivSumm : Summable (fun n : ℕ => f n * ((n : ℂ) * z ^ (n - 1))) :=
    Summable.of_norm_bounded huSumm fun n => hbound n z hzmem
  convert hmain using 1
  rw [hderivSumm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  rw [show n + 1 - 1 = n by omega]
  ring

noncomputable def zetaCoeff (n : ℕ) : ℂ :=
  (effectiveDivisorCount k F n : ℂ)

noncomputable def logEulerCoeff (m : ℕ) : ℂ :=
  if m = 0 then 0 else (logDerivCoeffNat (k := k) (F := F) m : ℂ) / (m : ℂ)

noncomputable def zetaDerivCoeff (n : ℕ) : ℂ :=
  (effectiveDivisorCount k F (n + 1) * (n + 1) : ℂ)

noncomputable def logDerivCoeff (n : ℕ) : ℂ :=
  (logDerivCoeffNat (k := k) (F := F) (n + 1) : ℂ)

noncomputable def evalSeries (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, f n * z ^ n

noncomputable def zetaEval (z : ℂ) : ℂ :=
  evalSeries (zetaCoeff (k := k) (F := F)) z

noncomputable def logEulerEval (z : ℂ) : ℂ :=
  evalSeries (logEulerCoeff (k := k) (F := F)) z

lemma card_k_pos [Finite k] : 0 < Nat.card k := by
  have := Finite.one_lt_card (α := k)
  omega

lemma card_k_one_le [Finite k] : 1 ≤ Nat.card k := le_of_lt (Finite.one_lt_card (α := k))

lemma summable_norm_zetaCoeff_series (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    Summable (fun n : ℕ => ‖zetaCoeff (k := k) (F := F) n * z ^ n‖) := by
  obtain ⟨C, hC⟩ := effectiveDivisorCount_le_poly hF hex
  have hC' : ∀ n : ℕ,
      effectiveDivisorCount k F n ≤ C * (n + 1) ^ 1 * Nat.card k ^ n := by
    intro n
    simpa using hC n
  have h := summable_norm_of_poly_bound (fun n => effectiveDivisorCount k F n)
    C 1 (Nat.card k) card_k_pos z hz hC'
  simpa [zetaCoeff] using h

lemma summable_norm_zetaDeriv_series (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    Summable (fun n : ℕ => ‖zetaDerivCoeff (k := k) (F := F) n * z ^ n‖) := by
  obtain ⟨C, hC⟩ := effectiveDivisorCount_le_poly hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := card_k_one_le
  have hbound : ∀ n : ℕ,
      effectiveDivisorCount k F (n + 1) * (n + 1) ≤ (2 * C * Q) * (n + 1) ^ 2 * Q ^ n := by
    intro n
    have h1 := hC (n + 1)
    have hn : n + 2 ≤ 2 * (n + 1) := by omega
    have hQpow : Q ^ (n + 1) = Q ^ n * Q := pow_succ Q n
    calc effectiveDivisorCount k F (n + 1) * (n + 1)
        ≤ (C * (n + 1 + 1) * Q ^ (n + 1)) * (n + 1) :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (C * (2 * (n + 1)) * (Q ^ n * Q)) * (n + 1) := by
          rw [hQpow]
          gcongr
      _ = (2 * C * Q) * (n + 1) ^ 2 * Q ^ n := by ring
  have h := summable_norm_of_poly_bound
    (fun n => effectiveDivisorCount k F (n + 1) * (n + 1))
    (2 * C * Q) 2 Q card_k_pos z hz hbound
  simpa [zetaDerivCoeff, Q] using h

lemma summable_norm_logDeriv_series (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    Summable (fun n : ℕ => ‖logDerivCoeff (k := k) (F := F) n * z ^ n‖) := by
  obtain ⟨C, hC⟩ := logDerivCoeffNat_le_poly hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := card_k_one_le
  have hbound : ∀ n : ℕ,
      logDerivCoeffNat (k := k) (F := F) (n + 1) ≤ (8 * C * Q) * (n + 1) ^ 3 * Q ^ n := by
    intro n
    have h1 := hC (n + 1)
    have hn : n + 2 ≤ 2 * (n + 1) := by omega
    have hQpow : Q ^ (n + 1) = Q ^ n * Q := pow_succ Q n
    calc logDerivCoeffNat (k := k) (F := F) (n + 1)
        ≤ C * (n + 1 + 1) ^ 3 * Q ^ (n + 1) := h1
      _ ≤ C * (2 * (n + 1)) ^ 3 * (Q ^ n * Q) := by
          rw [hQpow]
          gcongr
      _ = (8 * C * Q) * (n + 1) ^ 3 * Q ^ n := by ring
  have h := summable_norm_of_poly_bound
    (fun n => logDerivCoeffNat (k := k) (F := F) (n + 1))
    (8 * C * Q) 3 Q card_k_pos z hz hbound
  simpa [logDerivCoeff, Q] using h

lemma summable_norm_logEulerCoeff_series (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    Summable (fun m : ℕ => ‖logEulerCoeff (k := k) (F := F) m * z ^ m‖) := by
  obtain ⟨C, hC⟩ := logDerivCoeffNat_le_poly hF hex
  let Q := Nat.card k
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast card_k_pos (k := k)
  have hC0 : 0 ≤ (2 * (C : ℝ)) := by positivity
  have hbound : ∀ m : ℕ,
      ‖logEulerCoeff (k := k) (F := F) m‖ ≤
        (2 * (C : ℝ)) * ((m : ℝ) + 1) ^ 2 * (Q : ℝ) ^ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [logEulerCoeff]
    · have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hLcast : (logDerivCoeffNat (k := k) (F := F) m : ℝ) ≤
          (C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m := by
        exact_mod_cast hC m
      have hratio : ((m : ℝ) + 1) ^ 3 / (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
        rw [div_le_iff₀ hmposR]
        calc ((m : ℝ) + 1) ^ 3 = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) := by ring
          _ ≤ ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              linarith
          _ = 2 * ((m : ℝ) + 1) ^ 2 * (m : ℝ) := by ring
      have hnorm : ‖logEulerCoeff (k := k) (F := F) m‖ =
          (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ) := by
        simp only [logEulerCoeff, ite_eq_right hm.ne']
        rw [norm_div, Complex.norm_natCast, norm_natCast]
      rw [hnorm]
      have hstep : (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ) ≤
          ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) :=
        div_le_div_of_nonneg_right hLcast hmposR.le
      have hfactor : ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) =
          (C : ℝ) * (Q : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 / (m : ℝ)) := by
        field_simp [hmposR.ne']
      calc (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ)
          ≤ ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) := hstep
        _ = (C : ℝ) * (Q : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 / (m : ℝ)) := hfactor
        _ ≤ (C : ℝ) * (Q : ℝ) ^ m * (2 * ((m : ℝ) + 1) ^ 2) := by
            refine mul_le_mul_of_nonneg_left hratio ?_
            positivity
        _ = (2 * (C : ℝ)) * ((m : ℝ) + 1) ^ 2 * (Q : ℝ) ^ m := by ring
  have h := summable_norm_of_real_bound (logEulerCoeff (k := k) (F := F))
    (2 * (C : ℝ)) 2 Q card_k_pos z hz hbound
  simpa using h

lemma exists_zetaCoeff_bound (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖zetaCoeff (k := k) (F := F) n‖ ≤
        C * ((n : ℝ) + 1) ^ 1 * (Nat.card k : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := effectiveDivisorCount_le_poly hF hex
  refine ⟨(C : ℝ), Nat.cast_nonneg C, fun n => ?_⟩
  have hC' : effectiveDivisorCount k F n ≤ C * (n + 1) ^ 1 * Nat.card k ^ n := by
    simpa using hC n
  have hR : (effectiveDivisorCount k F n : ℝ) ≤
      (C : ℝ) * ((n : ℝ) + 1) ^ 1 * (Nat.card k : ℝ) ^ n := by
    exact_mod_cast hC'
  simpa [zetaCoeff] using hR

lemma exists_zetaDerivCoeff_bound (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖zetaDerivCoeff (k := k) (F := F) n‖ ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card k : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := effectiveDivisorCount_le_poly hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := card_k_one_le
  have hbound : ∀ n : ℕ,
      effectiveDivisorCount k F (n + 1) * (n + 1) ≤ (2 * C * Q) * (n + 1) ^ 2 * Q ^ n := by
    intro n
    have h1 := hC (n + 1)
    have hn : n + 2 ≤ 2 * (n + 1) := by omega
    have hQpow : Q ^ (n + 1) = Q ^ n * Q := pow_succ Q n
    calc effectiveDivisorCount k F (n + 1) * (n + 1)
        ≤ (C * (n + 1 + 1) * Q ^ (n + 1)) * (n + 1) :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (C * (2 * (n + 1)) * (Q ^ n * Q)) * (n + 1) := by
          rw [hQpow]
          gcongr
      _ = (2 * C * Q) * (n + 1) ^ 2 * Q ^ n := by ring
  refine ⟨((2 * C * Q : ℕ) : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  have hR : (effectiveDivisorCount k F (n + 1) * (n + 1) : ℝ) ≤
      ((2 * C * Q : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2 * (Q : ℝ) ^ n := by
    exact_mod_cast hbound n
  have hnorm : ‖zetaDerivCoeff (k := k) (F := F) n‖ =
      (effectiveDivisorCount k F (n + 1) * (n + 1) : ℝ) := by
    have h1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [zetaDerivCoeff, norm_mul, Complex.norm_natCast, h1]
  rw [hnorm]
  simpa [Q] using hR

lemma exists_logDerivCoeff_bound (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖logDerivCoeff (k := k) (F := F) n‖ ≤
        C * ((n : ℝ) + 1) ^ 3 * (Nat.card k : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := logDerivCoeffNat_le_poly hF hex
  let Q := Nat.card k
  have hQ1 : 1 ≤ Q := card_k_one_le
  have hbound : ∀ n : ℕ,
      logDerivCoeffNat (k := k) (F := F) (n + 1) ≤ (8 * C * Q) * (n + 1) ^ 3 * Q ^ n := by
    intro n
    have h1 := hC (n + 1)
    have hn : n + 2 ≤ 2 * (n + 1) := by omega
    have hQpow : Q ^ (n + 1) = Q ^ n * Q := pow_succ Q n
    calc logDerivCoeffNat (k := k) (F := F) (n + 1)
        ≤ C * (n + 1 + 1) ^ 3 * Q ^ (n + 1) := h1
      _ ≤ C * (2 * (n + 1)) ^ 3 * (Q ^ n * Q) := by
          rw [hQpow]
          gcongr
      _ = (8 * C * Q) * (n + 1) ^ 3 * Q ^ n := by ring
  refine ⟨((8 * C * Q : ℕ) : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  have hR : (logDerivCoeffNat (k := k) (F := F) (n + 1) : ℝ) ≤
      ((8 * C * Q : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 3 * (Q : ℝ) ^ n := by
    exact_mod_cast hbound n
  simpa [logDerivCoeff, Q] using hR

lemma exists_logEulerCoeff_bound (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖logEulerCoeff (k := k) (F := F) m‖ ≤
        C * ((m : ℝ) + 1) ^ 2 * (Nat.card k : ℝ) ^ m := by
  obtain ⟨C, hC⟩ := logDerivCoeffNat_le_poly hF hex
  let Q := Nat.card k
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast card_k_pos (k := k)
  refine ⟨2 * (C : ℝ), by positivity, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logEulerCoeff]
  · have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hLcast : (logDerivCoeffNat (k := k) (F := F) m : ℝ) ≤
        (C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m := by
      exact_mod_cast hC m
    have hratio : ((m : ℝ) + 1) ^ 3 / (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hmposR]
      calc ((m : ℝ) + 1) ^ 3 = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) := by ring
        _ ≤ ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            linarith
        _ = 2 * ((m : ℝ) + 1) ^ 2 * (m : ℝ) := by ring
    have hnorm : ‖logEulerCoeff (k := k) (F := F) m‖ =
        (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ) := by
      simp only [logEulerCoeff, ite_eq_right hm.ne']
      rw [norm_div, Complex.norm_natCast, norm_natCast]
    rw [hnorm]
    have hstep : (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ) ≤
        ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) :=
      div_le_div_of_nonneg_right hLcast hmposR.le
    have hfactor : ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) =
        (C : ℝ) * (Q : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 / (m : ℝ)) := by
      field_simp [hmposR.ne']
    calc (logDerivCoeffNat (k := k) (F := F) m : ℝ) / (m : ℝ)
        ≤ ((C : ℝ) * ((m : ℝ) + 1) ^ 3 * (Q : ℝ) ^ m) / (m : ℝ) := hstep
      _ = (C : ℝ) * (Q : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 / (m : ℝ)) := hfactor
      _ ≤ (C : ℝ) * (Q : ℝ) ^ m * (2 * ((m : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left hratio ?_
          positivity
      _ = (2 * (C : ℝ)) * ((m : ℝ) + 1) ^ 2 * (Q : ℝ) ^ m := by ring

lemma hasDerivAt_zetaEval (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    HasDerivAt (zetaEval (k := k) (F := F))
      (evalSeries (zetaDerivCoeff (k := k) (F := F)) z) z := by
  obtain ⟨C, hC0, hf⟩ := exists_zetaCoeff_bound hF hex
  have h := hasDerivAt_tsum_powerSeries (zetaCoeff (k := k) (F := F))
    C 1 (Nat.card k) card_k_pos hC0 hf z hz
  change HasDerivAt (fun w : ℂ => ∑' n : ℕ, zetaCoeff (k := k) (F := F) n * w ^ n)
    (evalSeries (zetaDerivCoeff (k := k) (F := F)) z) z
  convert h using 1
  unfold evalSeries
  refine tsum_congr fun n => ?_
  simp only [zetaDerivCoeff, zetaCoeff]
  push_cast
  ring

lemma hasDerivAt_logEulerEval (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    HasDerivAt (logEulerEval (k := k) (F := F))
      (evalSeries (logDerivCoeff (k := k) (F := F)) z) z := by
  obtain ⟨C, hC0, hf⟩ := exists_logEulerCoeff_bound hF hex
  have h := hasDerivAt_tsum_powerSeries (logEulerCoeff (k := k) (F := F))
    C 2 (Nat.card k) card_k_pos hC0 hf z hz
  change HasDerivAt (fun w : ℂ => ∑' n : ℕ, logEulerCoeff (k := k) (F := F) n * w ^ n)
    (evalSeries (logDerivCoeff (k := k) (F := F)) z) z
  convert h using 1
  unfold evalSeries
  refine tsum_congr fun n => ?_
  simp only [logEulerCoeff, logDerivCoeff]
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

lemma evalSeries_zeta_mul_logDeriv (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    zetaEval (k := k) (F := F) z *
        evalSeries (logDerivCoeff (k := k) (F := F)) z =
      evalSeries (zetaDerivCoeff (k := k) (F := F)) z := by
  have hf := summable_norm_zetaCoeff_series hF hex z hz
  have hg := summable_norm_logDeriv_series hF hex z hz
  unfold zetaEval evalSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  refine tsum_congr fun n => ?_
  have hnat := nat_identity (k := k) (F := F) hF (n + 1)
  have hcast := congrArg (fun t : ℕ => (t : ℂ)) hnat
  simp only [Nat.cast_sum, Nat.cast_mul] at hcast
  have hsum : (∑ j ∈ Finset.range (n + 1),
        (zetaCoeff (k := k) (F := F) j * z ^ j) *
          (logDerivCoeff (k := k) (F := F) (n - j) * z ^ (n - j))) =
      (∑ j ∈ Finset.range (n + 1),
        (effectiveDivisorCount k F j : ℂ) *
          (logDerivCoeffNat (k := k) (F := F) (n + 1 - j) : ℂ)) * z ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n + 1 := Finset.mem_range.mp hj
    have hjn : j ≤ n := by omega
    have hpow : z ^ j * z ^ (n - j) = z ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    simp only [zetaCoeff, logDerivCoeff]
    have hidx : n - j + 1 = n + 1 - j := by omega
    rw [hidx]
    calc (↑(effectiveDivisorCount k F j) * z ^ j) *
          (↑(logDerivCoeffNat (k := k) (F := F) (n + 1 - j)) * z ^ (n - j))
        = (↑(effectiveDivisorCount k F j) *
            ↑(logDerivCoeffNat (k := k) (F := F) (n + 1 - j))) *
            (z ^ j * z ^ (n - j)) := by ring
      _ = (↑(effectiveDivisorCount k F j) *
            ↑(logDerivCoeffNat (k := k) (F := F) (n + 1 - j))) * z ^ n := by
          rw [hpow]
  have hsum_eq : (∑ j ∈ Finset.range (n + 1),
        (effectiveDivisorCount k F j : ℂ) *
          (logDerivCoeffNat (k := k) (F := F) (n + 1 - j) : ℂ)) =
      zetaDerivCoeff (k := k) (F := F) n := by
    rw [zetaDerivCoeff, ← hcast]
    push_cast
    ring
  rw [hsum, hsum_eq]

lemma hasDerivAt_expLogEval (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    HasDerivAt (fun w : ℂ => Complex.exp (logEulerEval (k := k) (F := F) w))
      (Complex.exp (logEulerEval (k := k) (F := F) z) *
        evalSeries (logDerivCoeff (k := k) (F := F)) z) z := by
  have h := (Complex.hasDerivAt_exp (logEulerEval (k := k) (F := F) z)).comp z
    (hasDerivAt_logEulerEval hF hex z hz)
  exact h

lemma hasDerivAt_ratioEval (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    HasDerivAt (fun w : ℂ =>
        zetaEval (k := k) (F := F) w /
          Complex.exp (logEulerEval (k := k) (F := F) w)) 0 z := by
  have hζ := hasDerivAt_zetaEval hF hex z hz
  have hE := hasDerivAt_expLogEval hF hex z hz
  have hEne : Complex.exp (logEulerEval (k := k) (F := F) z) ≠ 0 :=
    Complex.exp_ne_zero _
  have hdiv := hζ.div hE hEne
  have hprod := evalSeries_zeta_mul_logDeriv hF hex z hz
  convert hdiv using 1
  have hnum : (evalSeries (zetaDerivCoeff (k := k) (F := F)) z *
        Complex.exp (logEulerEval (k := k) (F := F) z) -
      zetaEval (k := k) (F := F) z *
        (Complex.exp (logEulerEval (k := k) (F := F) z) *
          evalSeries (logDerivCoeff (k := k) (F := F)) z)) = 0 := by
    have hrearr : (evalSeries (zetaDerivCoeff (k := k) (F := F)) z *
          Complex.exp (logEulerEval (k := k) (F := F) z) -
        zetaEval (k := k) (F := F) z *
          (Complex.exp (logEulerEval (k := k) (F := F) z) *
            evalSeries (logDerivCoeff (k := k) (F := F)) z)) =
        evalSeries (zetaDerivCoeff (k := k) (F := F)) z *
          Complex.exp (logEulerEval (k := k) (F := F) z) -
        (zetaEval (k := k) (F := F) z *
          evalSeries (logDerivCoeff (k := k) (F := F)) z) *
          Complex.exp (logEulerEval (k := k) (F := F) z) := by ring
    rw [hrearr, hprod, sub_self]
  simp [hnum]

lemma zetaEval_zero (hF : IsFunctionField k F) :
    zetaEval (k := k) (F := F) 0 = 1 := by
  unfold zetaEval evalSeries
  rw [tsum_eq_single (0 : ℕ)]
  · simp [zetaCoeff, effectiveDivisorCount_zero hF]
  · intro n hn
    rw [zero_pow hn]
    simp

lemma logEulerEval_zero :
    logEulerEval (k := k) (F := F) 0 = 0 := by
  unfold logEulerEval evalSeries
  rw [tsum_eq_single (0 : ℕ)]
  · simp [logEulerCoeff]
  · intro n hn
    rw [zero_pow hn]
    simp

lemma zetaEval_ne_zero (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    zetaEval (k := k) (F := F) z ≠ 0 := by
  let R : ℝ := (Nat.card k : ℝ)⁻¹
  let ratio : ℂ → ℂ := fun w =>
    zetaEval (k := k) (F := F) w /
      Complex.exp (logEulerEval (k := k) (F := F) w)
  have hRpos : 0 < R := by
    have hQpos : (0 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast card_k_pos (k := k)
    exact inv_pos.mpr hQpos
  have hdiff : DifferentiableOn ℂ ratio (Metric.ball 0 R) := by
    intro x hx
    have hxnorm : ‖x‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    exact (hasDerivAt_ratioEval hF hex x hxnorm).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv ratio) 0 (Metric.ball 0 R) := by
    intro x hx
    have hxnorm : ‖x‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    simpa using (hasDerivAt_ratioEval hF hex x hxnorm).deriv
  have hmem0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hRpos
  have hmemz : z ∈ Metric.ball 0 R := by
    simpa [Metric.mem_ball, dist_zero_right, R] using hz
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hdiff hzero hmem0 hmemz
  have hratio0 : ratio 0 = 1 := by
    dsimp [ratio]
    rw [zetaEval_zero hF, logEulerEval_zero]
    simp
  have hratioz : ratio z = 1 := by
    rw [← hconst, hratio0]
  have hE : Complex.exp (logEulerEval (k := k) (F := F) z) ≠ 0 :=
    Complex.exp_ne_zero _
  have hzeq : zetaEval (k := k) (F := F) z =
      Complex.exp (logEulerEval (k := k) (F := F) z) := by
    have hrz := hratioz
    dsimp [ratio] at hrz
    exact (div_eq_one_iff_eq hE).mp hrz
  rw [hzeq]
  exact hE

lemma summable_norm_polynomial_coeff_series (p : Polynomial ℚ) (z : ℂ) :
    Summable (fun n : ℕ => ‖((p.coeff n : ℚ) : ℂ) * z ^ n‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) ?_
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  simp

lemma evalSeries_polynomial (p : Polynomial ℚ) (z : ℂ) :
    evalSeries (fun n : ℕ => ((p.coeff n : ℚ) : ℂ)) z =
      (p.map (algebraMap ℚ ℂ)).eval z := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  unfold evalSeries
  have hzero : ∀ n ∉ Finset.range (p.natDegree + 1),
      ((p.coeff n : ℚ) : ℂ) * z ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn]
    simp
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) hzero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

lemma evalSeries_mul_polynomial (f : PowerSeries ℚ) (p : Polynomial ℚ)
    (z : ℂ)
    (hf : Summable (fun n : ℕ =>
      ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖)) :
    evalSeries (fun n : ℕ => ((PowerSeries.coeff n f : ℚ) : ℂ)) z *
        (p.map (algebraMap ℚ ℂ)).eval z =
      evalSeries (fun n : ℕ =>
        ((PowerSeries.coeff n (f * (p : PowerSeries ℚ)) : ℚ) : ℂ)) z := by
  have hg : Summable (fun n : ℕ => ‖((p.coeff n : ℚ) : ℂ) * z ^ n‖) :=
    summable_norm_polynomial_coeff_series p z
  rw [← evalSeries_polynomial p z]
  unfold evalSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  refine tsum_congr fun n => ?_
  have hcoeff : (PowerSeries.coeff n (f * (p : PowerSeries ℚ)) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k f * p.coeff (n - k) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have hcoeffC : (((PowerSeries.coeff n (f * (p : PowerSeries ℚ)) : ℚ) : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        ((PowerSeries.coeff k f : ℚ) : ℂ) * ((p.coeff (n - k) : ℚ) : ℂ) := by
    exact_mod_cast hcoeff
  change (∑ k ∈ Finset.range (n + 1),
      (((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k) *
        (((p.coeff (n - k) : ℚ) : ℂ) * z ^ (n - k))) =
    (((PowerSeries.coeff n (f * (p : PowerSeries ℚ)) : ℚ) : ℂ)) * z ^ n
  rw [hcoeffC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < n + 1 := Finset.mem_range.mp hk
  have hkn : k ≤ n := by omega
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc (((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k) *
        (((p.coeff (n - k) : ℚ) : ℂ) * z ^ (n - k))
      = (((PowerSeries.coeff k f : ℚ) : ℂ) *
          ((p.coeff (n - k) : ℚ) : ℂ)) * (z ^ k * z ^ (n - k)) := by ring
    _ = (((PowerSeries.coeff k f : ℚ) : ℂ) *
          ((p.coeff (n - k) : ℚ) : ℂ)) * z ^ n := by rw [hpow]

lemma curveZetaSeries_eval_mul_denominator
    (hF : IsFunctionField k F) [Finite k] (hex : IsIntegrallyClosedIn k F)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
        (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
      (P : PowerSeries ℚ))
    (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    zetaEval (k := k) (F := F) z *
        ((zetaDenominator (Nat.card k : ℚ) (degreeIndex hF)).map
          (algebraMap ℚ ℂ)).eval z =
      (P.map (algebraMap ℚ ℂ)).eval z := by
  have hf := summable_norm_zetaCoeff_series hF hex z hz
  have hf' : Summable (fun n : ℕ =>
      ‖((PowerSeries.coeff n (curveZetaSeries k F) : ℚ) : ℂ) * z ^ n‖) := by
    simpa [zetaCoeff] using hf
  have hmul := evalSeries_mul_polynomial (curveZetaSeries k F)
    (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF)) z hf'
  rw [hP] at hmul
  have hzetaEval : evalSeries (fun n : ℕ =>
        ((PowerSeries.coeff n (curveZetaSeries k F) : ℚ) : ℂ)) z =
      zetaEval (k := k) (F := F) z := by
    unfold zetaEval zetaCoeff evalSeries
    refine tsum_congr fun n => ?_
    simp [coeff_curveZetaSeries]
  have hPeval : evalSeries (fun n : ℕ =>
        ((PowerSeries.coeff n ((P : Polynomial ℚ) : PowerSeries ℚ) : ℚ) : ℂ)) z =
      (P.map (algebraMap ℚ ℂ)).eval z := by
    have hcoeff : (fun n : ℕ =>
          ((PowerSeries.coeff n ((P : Polynomial ℚ) : PowerSeries ℚ) : ℚ) : ℂ)) =
        (fun n : ℕ => ((P.coeff n : ℚ) : ℂ)) := by
      funext n
      simp
    rw [hcoeff]
    exact evalSeries_polynomial P z
  rw [hzetaEval, hPeval] at hmul
  exact hmul

lemma zetaDenominator_eval_ne_zero [Finite k]
    {d : ℕ} (hd : 0 < d) (z : ℂ) (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    ((zetaDenominator (Nat.card k : ℚ) d).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hQpos : (0 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast card_k_pos (k := k)
  have hQ1 : (1 : ℝ) < (Nat.card k : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := k))
  have hz1 : ‖z‖ < 1 := by
    calc ‖z‖ < (Nat.card k : ℝ)⁻¹ := hz
      _ < 1 := inv_lt_one_of_one_lt₀ hQ1
  have hQz : ‖((Nat.card k : ℂ) * z)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]
    calc (Nat.card k : ℝ) * ‖z‖ < (Nat.card k : ℝ) * (Nat.card k : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hz hQpos
      _ = 1 := mul_inv_cancel₀ hQpos.ne'
  have hzpow : z ^ d ≠ 1 := by
    intro h
    have hnorm1 : ‖z ^ d‖ = 1 := by rw [h, norm_one]
    have hlt : ‖z ^ d‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz1 hd.ne'
    linarith
  have hQzpow : ((Nat.card k : ℂ) * z) ^ d ≠ 1 := by
    intro h
    have hnorm1 : ‖((Nat.card k : ℂ) * z) ^ d‖ = 1 := by rw [h, norm_one]
    have hlt : ‖((Nat.card k : ℂ) * z) ^ d‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hQz hd.ne'
    linarith
  have hDeval : ((zetaDenominator (Nat.card k : ℚ) d).map
        (algebraMap ℚ ℂ)).eval z =
      (1 - z ^ d) * (1 - (((Nat.card k : ℂ) * z) ^ d)) := by
    simp [zetaDenominator_def]
  rw [hDeval]
  refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hzpow)) ?_
  exact sub_ne_zero.mpr (Ne.symm hQzpow)

/-- If `P` is the numerator of the curve zeta function in
`Z(T) · (1 - T^d)(1 - (Q T)^d) = P(T)`, then every zero of `P` has modulus at least `Q⁻¹`. -/
theorem curveZetaSeries_root_norm_ge (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
        (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
      (P : PowerSeries ℚ))
    {z : ℂ} (hzroot : (P.map (algebraMap ℚ ℂ)).eval z = 0) :
    (Nat.card k : ℝ)⁻¹ ≤ ‖z‖ := by
  by_contra hge
  have hz : ‖z‖ < (Nat.card k : ℝ)⁻¹ := lt_of_not_ge hge
  have hid := curveZetaSeries_eval_mul_denominator hF hex P hP z hz
  rw [hzroot] at hid
  have hzene := zetaEval_ne_zero hF hex z hz
  have hDne := zetaDenominator_eval_ne_zero (d := degreeIndex hF) (degreeIndex_pos hF) z hz
  exact (mul_ne_zero hzene hDne) hid

/-- Every reciprocal root `α` of the numerator polynomial satisfies `‖α‖ ≤ Q`. -/
theorem curveZetaSeries_reciprocalRoot_norm_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
        (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
      (P : PowerSeries ℚ))
    {α : ℂ} (hα : (P.map (algebraMap ℚ ℂ)).eval α⁻¹ = 0) :
    ‖α‖ ≤ (Nat.card k : ℝ) := by
  have hQpos : (0 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast card_k_pos (k := k)
  by_cases hα0 : α = 0
  · subst α
    simp
  · have hanorm : 0 < ‖α‖ := norm_pos_iff.mpr hα0
    have h := curveZetaSeries_root_norm_ge hF hex P hP hα
    rw [norm_inv] at h
    exact (inv_le_inv₀ hQpos hanorm).mp h

end CarlitzAxSchanuel.Chebotarev
