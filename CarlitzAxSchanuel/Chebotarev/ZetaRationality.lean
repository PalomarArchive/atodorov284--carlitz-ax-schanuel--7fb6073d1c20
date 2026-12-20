module

public import CarlitzAxSchanuel.Chebotarev.EffectiveDivisorsClassNumber
public import CarlitzAxSchanuel.Chebotarev.DegreeIndex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Rationality of the curve zeta function

For a function field `F / k` over a finite exact constant field `k`, the divisor zeta
function `Z(T) = ∑_{n ≥ 0} a_n T^n` (where `a_n` counts effective divisors of degree `n`)
is rational with simple poles at `T = 1` and `T = |k|⁻¹`.
-/

public section

open scoped Classical

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The number of effective divisors of degree `n` of `F / k`. -/
@[expose] noncomputable def effectiveDivisorCount (k F : Type*) [Field k] [Field F] [Algebra k F]
    (n : ℕ) : ℕ :=
  {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}.ncard

/-- Unfolding lemma for `effectiveDivisorCount`. -/
theorem effectiveDivisorCount_def (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :
    effectiveDivisorCount k F n =
      {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}.ncard := rfl

/-- The curve zeta function as a formal power series over `ℚ`, with coefficient of `T^n`
the number of effective divisors of degree `n`. -/
@[expose] noncomputable def curveZetaSeries (k F : Type*) [Field k] [Field F] [Algebra k F] :
    PowerSeries ℚ :=
  PowerSeries.mk fun n => (effectiveDivisorCount k F n : ℚ)

/-- Unfolding lemma for `curveZetaSeries`. -/
theorem curveZetaSeries_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    curveZetaSeries k F =
      PowerSeries.mk fun n => (effectiveDivisorCount k F n : ℚ) := rfl

@[simp]
theorem coeff_curveZetaSeries (n : ℕ) :
    PowerSeries.coeff n (curveZetaSeries k F) = (effectiveDivisorCount k F n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- A degree `n` is realized by a divisor exactly when the degree index divides `n`. -/
theorem exists_degree_iff_degreeIndex_dvd (hF : IsFunctionField k F) (n : ℕ) :
    (∃ D : Divisor k F, Divisor.degree D = (n : ℤ)) ↔ degreeIndex hF ∣ n := by
  have hrange := range_degreeClass_eq_zmultiples_degreeIndex hF
  constructor
  · rintro ⟨D, hD⟩
    have hmem : Divisor.degree D ∈ (Divisor.degreeClass hF).range := by
      refine ⟨(Place.orderSystem hF).divisorClass D, ?_⟩
      rw [Divisor.degreeClass_divisorClass]
    rw [hrange, Int.mem_zmultiples_iff, hD] at hmem
    exact Int.natCast_dvd_natCast.mp hmem
  · intro hdvd
    have hmem : (n : ℤ) ∈ (Divisor.degreeClass hF).range := by
      rw [hrange, Int.mem_zmultiples_iff]
      exact Int.natCast_dvd_natCast.mpr hdvd
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c
    refine ⟨D, ?_⟩
    rw [← hc, ← hD, Divisor.degreeClass_divisorClass]

variable [Finite k]

/-- **Eventual effective-divisor count with the degree index.** In every sufficiently large
degree `n`, the number of effective divisors of degree `n` is the class number times
`∑_{i < n + 1 - g} |k|^i` when the degree index divides `n`, and zero otherwise. -/
theorem exists_forall_effectiveDivisorCount_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℤ, ∀ n : ℕ, C ≤ (n : ℤ) →
      effectiveDivisorCount k F n =
        if degreeIndex hF ∣ n then
          Divisor.classNumber hF *
            ∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i
        else 0 := by
  obtain ⟨c, hc⟩ := exists_forall_ncard_effectiveDivisors_degree hF hex
  have hdvd := exists_degree_iff_degreeIndex_dvd (k := k) (F := F) hF
  refine ⟨c, fun n hn => ?_⟩
  have hcnt := hc n hn
  change {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}.ncard = _
  rw [hcnt]
  by_cases h : degreeIndex hF ∣ n
  · rw [ite_eq_left h, ite_eq_left ((hdvd n).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hreal => h ((hdvd n).mp hreal))]

/-- The geometric power series `∑_{j ≥ 0} a^j T^{dj}`. -/
noncomputable def geomSeries (a : ℚ) (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if d ∣ n then a ^ (n / d) else 0

theorem coeff_geomSeries (a : ℚ) (d n : ℕ) :
    PowerSeries.coeff n (geomSeries a d) =
      if d ∣ n then a ^ (n / d) else 0 :=
  PowerSeries.coeff_mk n _

theorem geomSeries_mul_one_sub {a : ℚ} {d : ℕ} (hd : 0 < d) :
    geomSeries a d * (1 - PowerSeries.C a * PowerSeries.X ^ d) = 1 := by
  apply PowerSeries.ext
  intro n
  have hsub : geomSeries a d * (1 - PowerSeries.C a * PowerSeries.X ^ d) =
      geomSeries a d - (PowerSeries.C a * geomSeries a d) * PowerSeries.X ^ d := by ring
  rw [hsub, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C_mul,
    coeff_geomSeries, coeff_geomSeries, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst n
    have hd0 : ¬ d ≤ 0 := by omega
    simp [hd0]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    rw [ite_eq_right hn0]
    by_cases hdz : d ∣ n
    · have hdlen : d ≤ n := Nat.le_of_dvd hnpos hdz
      have hqpos : 0 < n / d := Nat.div_pos hdlen hd
      have hq : d * (n / d) = n := Nat.mul_div_cancel' hdz
      have hnd : n - d = d * (n / d - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, hq]
      have hdiv : (n - d) / d = n / d - 1 := by
        rw [hnd, Nat.mul_div_cancel_left _ hd]
      have hdnd : d ∣ n - d := by rw [hnd]; exact dvd_mul_right d _
      rw [ite_eq_left hdz, ite_eq_left hdlen, ite_eq_left hdnd, hdiv]
      have hpow : a * a ^ (n / d - 1) = a ^ (n / d) := by
        rw [← pow_succ', Nat.sub_add_cancel hqpos]
      rw [hpow, sub_self]
    · rw [ite_eq_right hdz]
      by_cases hdlen : d ≤ n
      · have hndnd : ¬ d ∣ n - d := by
          intro h
          apply hdz
          have := Nat.dvd_add h (dvd_refl d)
          rwa [Nat.sub_add_cancel hdlen] at this
        rw [ite_eq_left hdlen, ite_eq_right hndnd]
        simp
      · rw [ite_eq_right hdlen]
        simp

/-- The least multiple of `d` that is at least `C`. -/
theorem exists_multiple_ge {d : ℕ} (hd : 0 < d) (C : ℕ) :
    ∃ m : ℕ, C ≤ m ∧ d ∣ m ∧ ∀ n : ℕ, C ≤ n → d ∣ n → m ≤ n := by
  refine ⟨d * ((C + d - 1) / d), ?_, ⟨(C + d - 1) / d, rfl⟩, fun n hn hdn => ?_⟩
  · have hdiv := Nat.div_add_mod (C + d - 1) d
    have hmod := Nat.mod_lt (C + d - 1) hd
    omega
  · obtain ⟨q, rfl⟩ := hdn
    have hlt : (C + d - 1) / d < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have hqd : C + d - 1 < (q + 1) * d := by
        rw [Nat.succ_mul, mul_comm q d]
        omega
      exact hqd
    have hk : (C + d - 1) / d ≤ q := Nat.lt_succ_iff.mp hlt
    exact Nat.mul_le_mul_left d hk

/-- The denominator polynomial `(1 - T^d)(1 - (Q T)^d)` of the curve zeta function. -/
@[expose] noncomputable def zetaDenominator (Q : ℚ) (d : ℕ) : Polynomial ℚ :=
  (1 - Polynomial.X ^ d) * (1 - (Polynomial.C Q * Polynomial.X) ^ d)

/-- Unfolding lemma for `zetaDenominator`. -/
theorem zetaDenominator_def (Q : ℚ) (d : ℕ) :
    zetaDenominator Q d =
      (1 - Polynomial.X ^ d) * (1 - (Polynomial.C Q * Polynomial.X) ^ d) := rfl

theorem coe_zetaDenominator (Q : ℚ) (d : ℕ) :
    (zetaDenominator Q d : PowerSeries ℚ) =
      (1 - PowerSeries.X ^ d) * (1 - (PowerSeries.C Q * PowerSeries.X) ^ d) := by
  simp [zetaDenominator]

/-- The tail generating series of the zeta function after subtracting the initial terms. -/
noncomputable def zetaTailSeries (Q : ℚ) (m g d : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (Q ^ (m + 1 - g)) * (PowerSeries.X ^ m * geomSeries (Q ^ d) d) -
    PowerSeries.X ^ m * geomSeries 1 d

theorem coeff_zetaTailSeries (Q : ℚ) (m g d n : ℕ) (hg : g ≤ m) :
    PowerSeries.coeff n (zetaTailSeries Q m g d) =
      if m ≤ n then (if d ∣ n - m then Q ^ (n + 1 - g) - 1 else 0) else 0 := by
  rw [zetaTailSeries, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul', coeff_geomSeries, coeff_geomSeries]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn]
    by_cases hd : d ∣ n - m
    · rw [ite_eq_left hd]
      have hpow : (Q ^ d) ^ ((n - m) / d) = Q ^ (n - m) := by
        rw [← pow_mul, Nat.mul_div_cancel' hd]
      have hexp : m + 1 - g + (n - m) = n + 1 - g := by omega
      rw [hpow, ← pow_add, hexp]
      simp [hmn, hd]
    · simp [hd]
  · simp [hmn]

theorem nat_geomSum_cast (a : ℕ) (ha : (a : ℚ) ≠ 1) (r : ℕ) :
    ((∑ i ∈ Finset.range r, a ^ i : ℕ) : ℚ) = ((a : ℚ) ^ r - 1) / ((a : ℚ) - 1) := by
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact geom_sum_eq ha r

/-- **Rationality of the curve zeta function with simple poles at `1` and `|k|⁻¹`.**
For a function field `F / k` over a finite exact constant field `k`, the generating series
`Z(T) = ∑_{n ≥ 0} a_n T^n` of effective-divisor counts satisfies
`Z(T) · (1 - T^d)(1 - (|k| T)^d) = P(T)` for a polynomial `P`, where `d` is the degree
index of `F / k`; moreover `P(1) ≠ 0` and `P(|k|⁻¹) ≠ 0`, so the poles at `1` and `|k|⁻¹`
are simple and genuine. -/
theorem exists_curveZetaSeries_rational (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ P : Polynomial ℚ,
      curveZetaSeries k F *
          (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ) ∧
      P.eval 1 ≠ 0 ∧ P.eval ((Nat.card k : ℚ)⁻¹) ≠ 0 := by
  classical
  let d : ℕ := degreeIndex hF
  have hd : 0 < d := degreeIndex_pos (k := k) (F := F) hF
  have hdvd := exists_degree_iff_degreeIndex_dvd (k := k) (F := F) hF
  obtain ⟨c, hc⟩ := exists_forall_ncard_effectiveDivisors_degree hF hex
  let C : ℤ := max c (genus k F : ℤ)
  have hCge_c : c ≤ C := le_max_left _ _
  have hCge_g : (genus k F : ℤ) ≤ C := le_max_right _ _
  have hCnonneg : 0 ≤ C := le_trans (Int.natCast_nonneg _) hCge_g
  let cN : ℕ := C.toNat
  have hcN : (cN : ℤ) = C := Int.toNat_of_nonneg hCnonneg
  have hgn : genus k F ≤ cN := by
    have h : (genus k F : ℤ) ≤ (cN : ℤ) := by rw [hcN]; exact hCge_g
    exact_mod_cast h
  obtain ⟨m, hmC, hdm, hmin⟩ := exists_multiple_ge hd cN
  have hgm : genus k F ≤ m := le_trans hgn hmC
  have hC_le_m : c ≤ (m : ℤ) := by
    have h : (cN : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmC
    rw [hcN] at h
    exact le_trans hCge_c h
  let Q : ℚ := Nat.card k
  have hQ1 : (1 : ℚ) < Q := by
    dsimp [Q]
    exact_mod_cast (Finite.one_lt_card (α := k))
  have hQsub : Q - 1 ≠ 0 := by linarith
  let hclass : ℚ := (Divisor.classNumber hF : ℚ)
  have hclass_pos : 0 < hclass := by
    dsimp [hclass]
    exact_mod_cast (Divisor.classNumber_pos (hF := hF))
  let Rpoly : Polynomial ℚ := PowerSeries.trunc m (curveZetaSeries k F)
  let tailPoly : Polynomial ℚ :=
    Polynomial.C (Q ^ (m + 1 - genus k F)) * Polynomial.X ^ m * (1 - Polynomial.X ^ d) -
      Polynomial.X ^ m * (1 - (Polynomial.C Q * Polynomial.X) ^ d)
  let P : Polynomial ℚ :=
    Rpoly * zetaDenominator Q d + Polynomial.C (hclass / (Q - 1)) * tailPoly
  refine ⟨P, ?_, ?_, ?_⟩
  · have hZ : curveZetaSeries k F =
        (Rpoly : PowerSeries ℚ) + PowerSeries.C (hclass / (Q - 1)) *
          zetaTailSeries Q m (genus k F) d := by
      apply PowerSeries.ext
      intro n
      have hR : PowerSeries.coeff n (Rpoly : PowerSeries ℚ) =
          if n < m then PowerSeries.coeff n (curveZetaSeries k F) else 0 := by
        change PowerSeries.coeff n
          ((PowerSeries.trunc m (curveZetaSeries k F)) : PowerSeries ℚ) = _
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      rw [map_add, PowerSeries.coeff_C_mul, coeff_zetaTailSeries Q m (genus k F) d n hgm, hR]
      by_cases hnm : n < m
      · rw [ite_eq_left hnm]
        have hnot : ¬ m ≤ n := by omega
        simp [hnot]
      · have hmn : m ≤ n := by omega
        rw [ite_eq_right hnm, zero_add, coeff_curveZetaSeries, ite_eq_left hmn]
        have hdvd_sub : d ∣ n - m ↔ d ∣ n := by
          constructor
          · intro h
            have := Nat.dvd_add h hdm
            rwa [Nat.sub_add_cancel hmn] at this
          · intro h
            exact Nat.dvd_sub h hdm
        have hnC : c ≤ (n : ℤ) := by
          have h : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
          exact le_trans hC_le_m h
        have hcount := hc n hnC
        by_cases hdiv : d ∣ n
        · rw [ite_eq_left (hdvd_sub.mpr hdiv)]
          have hreal : ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) := (hdvd n).mpr hdiv
          have hcount' : effectiveDivisorCount k F n =
              Divisor.classNumber hF *
                ∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i := by
            dsimp [effectiveDivisorCount]
            rw [hcount, ite_eq_left hreal]
          change (effectiveDivisorCount k F n : ℚ) =
            (hclass / (Q - 1)) * (Q ^ (n + 1 - genus k F) - 1)
          rw [hcount', Nat.cast_mul]
          have hgeom : ((∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i : ℕ) : ℚ) =
              (Q ^ (n + 1 - genus k F) - 1) / (Q - 1) := by
            have := nat_geomSum_cast (Nat.card k) (by dsimp [Q] at hQ1; linarith) (n + 1 - genus k F)
            simpa [Q] using this
          rw [hgeom]
          dsimp [hclass]
          field_simp
        · rw [ite_eq_right (fun h => hdiv (hdvd_sub.mp h))]
          have hreal : ¬ ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) :=
            fun h => hdiv ((hdvd n).mp h)
          have hcount' : effectiveDivisorCount k F n = 0 := by
            dsimp [effectiveDivisorCount]
            rw [hcount, ite_eq_right hreal]
          rw [hcount']
          simp
    have hZeq : (Rpoly : PowerSeries ℚ) + PowerSeries.C (hclass / (Q - 1)) *
        zetaTailSeries Q m (genus k F) d = curveZetaSeries k F := hZ.symm
    rw [hZ]
    have htail : zetaTailSeries Q m (genus k F) d *
        (zetaDenominator Q d : PowerSeries ℚ) = (tailPoly : PowerSeries ℚ) := by
      rw [coe_zetaDenominator]
      have hmul_pow : (PowerSeries.C Q * PowerSeries.X) ^ d =
          PowerSeries.C (Q ^ d) * PowerSeries.X ^ d := by
        rw [mul_pow]
        congr 1
        exact (map_pow PowerSeries.C Q d).symm
      have hGQ : geomSeries (Q ^ d) d *
          (1 - (PowerSeries.C Q * PowerSeries.X) ^ d) = 1 := by
        rw [hmul_pow]
        exact geomSeries_mul_one_sub hd
      have hG1 : geomSeries 1 d * (1 - PowerSeries.X ^ d) = 1 := by
        simpa using geomSeries_mul_one_sub (a := (1 : ℚ)) (d := d) hd
      rw [zetaTailSeries]
      calc
        (PowerSeries.C (Q ^ (m + 1 - genus k F)) *
              (PowerSeries.X ^ m * geomSeries (Q ^ d) d) -
            PowerSeries.X ^ m * geomSeries 1 d) *
            ((1 - PowerSeries.X ^ d) * (1 - (PowerSeries.C Q * PowerSeries.X) ^ d))
            = PowerSeries.C (Q ^ (m + 1 - genus k F)) * PowerSeries.X ^ m * (1 - PowerSeries.X ^ d) *
                (geomSeries (Q ^ d) d * (1 - (PowerSeries.C Q * PowerSeries.X) ^ d)) -
              PowerSeries.X ^ m * (1 - (PowerSeries.C Q * PowerSeries.X) ^ d) *
                (geomSeries 1 d * (1 - PowerSeries.X ^ d)) := by ring
        _ = PowerSeries.C (Q ^ (m + 1 - genus k F)) * PowerSeries.X ^ m * (1 - PowerSeries.X ^ d) -
              PowerSeries.X ^ m * (1 - (PowerSeries.C Q * PowerSeries.X) ^ d) := by
            rw [hGQ, hG1]
            ring
        _ = (tailPoly : PowerSeries ℚ) := by
            simp [tailPoly]
    have hPco : (P : PowerSeries ℚ) =
        (Rpoly : PowerSeries ℚ) * (zetaDenominator Q d : PowerSeries ℚ) +
          PowerSeries.C (hclass / (Q - 1)) * (tailPoly : PowerSeries ℚ) := by
      simp [P]
    rw [add_mul, mul_assoc, htail, hPco]
  · intro heval
    have hPval : P.eval 1 =
        Rpoly.eval 1 * (zetaDenominator Q d).eval 1 +
          hclass / (Q - 1) * tailPoly.eval 1 := by
      simp [P, Polynomial.eval_add, Polynomial.eval_mul]
    have hden1 : (zetaDenominator Q d).eval 1 = 0 := by
      simp [zetaDenominator]
    have htail1 : tailPoly.eval 1 = Q ^ d - 1 := by
      simp [tailPoly]
    rw [hPval, hden1, mul_zero, zero_add, htail1] at heval
    have hQd : (1 : ℚ) < Q ^ d := one_lt_pow₀ hQ1 hd.ne'
    have hpos : 0 < Q ^ d - 1 := by linarith
    have hcpos : 0 < hclass / (Q - 1) := div_pos hclass_pos (by linarith)
    exact (mul_pos hcpos hpos).ne' heval
  · intro heval
    have hPval : P.eval Q⁻¹ =
        Rpoly.eval Q⁻¹ * (zetaDenominator Q d).eval Q⁻¹ +
          hclass / (Q - 1) * tailPoly.eval Q⁻¹ := by
      simp [P, Polynomial.eval_add, Polynomial.eval_mul]
    have hdeninv : (zetaDenominator Q d).eval Q⁻¹ = 0 := by
      have hQ0 : Q ≠ 0 := by linarith
      simp [zetaDenominator, hQ0]
    have htailinv : tailPoly.eval Q⁻¹ ≠ 0 := by
      have hQ0 : Q ≠ 0 := by linarith
      have hQinv0 : Q⁻¹ ≠ 0 := inv_ne_zero hQ0
      have hlt : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ1
      have hpow_lt : (Q⁻¹) ^ d < 1 := by
        have hpos : 0 < Q⁻¹ := inv_pos.mpr (by linarith)
        exact pow_lt_one₀ hpos.le hlt hd.ne'
      have hpow_ne : (Q⁻¹) ^ d ≠ 1 := by linarith
      have h1 : (1 : ℚ) - (Q⁻¹) ^ d ≠ 0 := by linarith
      have h2 : 1 - (Q * Q⁻¹) ^ d = 0 := by
        rw [mul_inv_cancel₀ hQ0]
        norm_num
      simp only [tailPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [h2]
      simp only [mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ hQinv0)) h1
    rw [hPval, hdeninv, mul_zero, zero_add] at heval
    have hcpos : 0 < hclass / (Q - 1) := div_pos hclass_pos (by linarith)
    exact (mul_ne_zero hcpos.ne' htailinv) heval

theorem zetaDenominator_eval_one (Q : ℚ) (d : ℕ) :
    (zetaDenominator Q d).eval 1 = 0 := by
  simp [zetaDenominator]

theorem zetaDenominator_eval_inv (Q : ℚ) (hQ : Q ≠ 0) (d : ℕ) :
    (zetaDenominator Q d).eval Q⁻¹ = 0 := by
  simp [zetaDenominator, mul_inv_cancel₀ hQ]

/-- At `T = 1` the denominator has a simple zero: it factors as `(1 - T)` times a factor
nonzero at `1`. -/
theorem exists_simpleRoot_one_zetaDenominator (Q : ℚ) (hQ : 1 < Q) {d : ℕ} (hd : 0 < d) :
    ∃ H : Polynomial ℚ, zetaDenominator Q d = (1 - Polynomial.X) * H ∧ H.eval 1 ≠ 0 := by
  refine ⟨(∑ i ∈ Finset.range d, Polynomial.X ^ i) *
      (1 - (Polynomial.C Q * Polynomial.X) ^ d), ?_, ?_⟩
  · unfold zetaDenominator
    rw [← mul_assoc, mul_comm (1 - Polynomial.X),
      geom_sum_mul_neg Polynomial.X d]
  · have hQd : (1 : ℚ) < Q ^ d := one_lt_pow₀ hQ hd.ne'
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hne : (1 : ℚ) - Q ^ d ≠ 0 := by linarith
    simp [hdQ, hne]

/-- At `T = Q⁻¹` the denominator has a simple zero: it factors as `(1 - Q T)` times a factor
nonzero at `Q⁻¹`. -/
theorem exists_simpleRoot_inv_zetaDenominator (Q : ℚ) (hQ : 1 < Q) {d : ℕ} (hd : 0 < d) :
    ∃ H : Polynomial ℚ,
      zetaDenominator Q d = (1 - Polynomial.C Q * Polynomial.X) * H ∧ H.eval Q⁻¹ ≠ 0 := by
  refine ⟨(1 - Polynomial.X ^ d) *
      (∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i), ?_, ?_⟩
  · unfold zetaDenominator
    calc
      (1 - Polynomial.X ^ d) * (1 - (Polynomial.C Q * Polynomial.X) ^ d)
          = (1 - Polynomial.X ^ d) *
              ((1 - Polynomial.C Q * Polynomial.X) *
                ∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i) := by
            rw [mul_comm (1 - Polynomial.C Q * Polynomial.X),
              geom_sum_mul_neg (Polynomial.C Q * Polynomial.X) d]
      _ = (1 - Polynomial.C Q * Polynomial.X) *
            ((1 - Polynomial.X ^ d) *
              ∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i) := by ring
  · have hQ0 : Q ≠ 0 := by linarith
    have hmul : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ0
    have hlt : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ
    have hpos : 0 < Q⁻¹ := inv_pos.mpr (by linarith)
    have hpow_lt : (Q⁻¹) ^ d < 1 := pow_lt_one₀ hpos.le hlt hd.ne'
    have h1 : (1 : ℚ) - (Q⁻¹) ^ d ≠ 0 := by linarith
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hsum : (∑ i ∈ Finset.range d,
        Polynomial.eval Q⁻¹ ((Polynomial.C Q * Polynomial.X) ^ i)) = (d : ℚ) := by
      have hterm : ∀ i ∈ Finset.range d,
          Polynomial.eval Q⁻¹ ((Polynomial.C Q * Polynomial.X) ^ i) = 1 := by
        intro i _
        simp [hmul]
      calc
        ∑ i ∈ Finset.range d, Polynomial.eval Q⁻¹ ((Polynomial.C Q * Polynomial.X) ^ i)
            = ∑ _i ∈ Finset.range d, (1 : ℚ) := Finset.sum_congr rfl hterm
        _ = (d : ℚ) := by simp
    have hsumEval : Polynomial.eval Q⁻¹
        (∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i) = (d : ℚ) := by
      have hmap := map_sum (Polynomial.evalRingHom (Q⁻¹))
        (fun i : ℕ => (Polynomial.C Q * Polynomial.X) ^ i) (Finset.range d)
      have hmap' : Polynomial.eval Q⁻¹
          (∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i) =
          ∑ i ∈ Finset.range d, Polynomial.eval Q⁻¹ ((Polynomial.C Q * Polynomial.X) ^ i) := by
        simpa only [Polynomial.coe_evalRingHom] using hmap
      rw [hmap', hsum]
    have hH : ((1 - Polynomial.X ^ d) *
        (∑ i ∈ Finset.range d, (Polynomial.C Q * Polynomial.X) ^ i)).eval Q⁻¹ =
        (1 - (Q⁻¹) ^ d) * (d : ℚ) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hsumEval]
    rw [hH]
    exact mul_ne_zero h1 hdQ

end CarlitzAxSchanuel.Chebotarev
