module

public import CarlitzAxSchanuel.Chebotarev.ZetaAverage
public import CarlitzAxSchanuel.Chebotarev.ZetaRootBound
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # Spectral average of the normalized zeta point count (Z03b)

For a function field `F/k` over a finite exact constant field `k` with degree index one,
write `Z(T)(1-T)(1-|k|T)=P(T)`. The logarithmic derivative identity gives, for `n > 0`,
`logDerivCoeffNat n = 1 + |k|^n - ∑_{ρ root of P} ρ^{-n}`. Combining this with the root
bound `curveZetaSeries_root_norm_ge` and the Cesàro averaging `ZetaAverage` yields a
cofinally large degree `1 + r*j` with `logDerivCoeffNat (1+r*j) ≥ |k|^(1+r*j)/2`, provided
the normalized reciprocal roots `(|k| ρ)^{-1}` are not `r`-th roots of unity. -/

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology

/-- Coefficients of `1 / (X - z)` for `z ≠ 0`. -/
noncomputable def invLinearSeries (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n : ℕ => - (z⁻¹) ^ (n + 1))

lemma invLinearSeries_mul (z : ℂ) (hz : z ≠ 0) :
    (PowerSeries.X - PowerSeries.C z) * invLinearSeries z = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]
    simp [invLinearSeries, PowerSeries.coeff_mk]
    field_simp [hz]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp [invLinearSeries, PowerSeries.coeff_mk, pow_succ, mul_comm]
    field_simp [hz]
    ring

lemma invLinearSeries_eq_inv (z : ℂ) (hz : z ≠ 0) :
    invLinearSeries z = (PowerSeries.X - PowerSeries.C z)⁻¹ := by
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · simpa [mul_comm] using invLinearSeries_mul z hz
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_X,
      PowerSeries.coeff_C]
    simpa using hz

noncomputable def rootLogTerm (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.X * invLinearSeries z

lemma coeff_rootLogTerm_zero (z : ℂ) : PowerSeries.coeff 0 (rootLogTerm z) = 0 := by
  simp [rootLogTerm, PowerSeries.coeff_zero_X_mul]

lemma coeff_rootLogTerm_succ (z : ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (rootLogTerm z) = - (z⁻¹) ^ (n + 1) := by
  rw [rootLogTerm, PowerSeries.coeff_succ_X_mul]
  simp [invLinearSeries, PowerSeries.coeff_mk]

lemma derivative_X_sub_C (z : ℂ) :
    PowerSeries.derivative (PowerSeries.X - PowerSeries.C z) = 1 := by
  simp

lemma logDeriv_factor_eq_rootLogTerm (z : ℂ) (hz : z ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.X - PowerSeries.C z) *
        (PowerSeries.X - PowerSeries.C z)⁻¹ = rootLogTerm z := by
  rw [derivative_X_sub_C, ← invLinearSeries_eq_inv z hz]
  simp [rootLogTerm]

lemma constantCoeff_factor_ne_zero (z : ℂ) (hz : z ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C z) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_X,
    PowerSeries.coeff_C]
  simpa using hz

lemma logDeriv_prod_multiset (s : Multiset ℂ) (hs : ∀ z ∈ s, z ≠ 0) :
    let f : ℂ⟦X⟧ := (s.map (fun z => PowerSeries.X - PowerSeries.C z)).prod
    PowerSeries.constantCoeff f ≠ 0 ∧
      PowerSeries.X * PowerSeries.derivative f * f⁻¹ =
        (s.map rootLogTerm).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons z s ih =>
    have hz : z ≠ 0 := hs z (Multiset.mem_cons_self z s)
    have hs' : ∀ w ∈ s, w ≠ 0 := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    obtain ⟨hconst_s, hprod_s⟩ := ih hs'
    let u : ℂ⟦X⟧ := PowerSeries.X - PowerSeries.C z
    let v : ℂ⟦X⟧ := (s.map (fun w => PowerSeries.X - PowerSeries.C w)).prod
    have hconst_u : PowerSeries.constantCoeff u ≠ 0 := constantCoeff_factor_ne_zero z hz
    have hconst_v : PowerSeries.constantCoeff v ≠ 0 := hconst_s
    have hconst_uv : PowerSeries.constantCoeff (u * v) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hconst_u hconst_v
    have hderiv : PowerSeries.derivative (u * v) =
        u * PowerSeries.derivative v + v * PowerSeries.derivative u := by
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    have hunit : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hconst_u
    have hvit : v * v⁻¹ = 1 := PowerSeries.mul_inv_cancel v hconst_v
    have hinv_uv : (u * v)⁻¹ = v⁻¹ * u⁻¹ := by
      rw [PowerSeries.mul_inv_rev]
    refine ⟨?_, ?_⟩
    · simpa [u, v] using hconst_uv
    · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      change PowerSeries.X * PowerSeries.derivative (u * v) * (u * v)⁻¹ =
        rootLogTerm z + (s.map rootLogTerm).sum
      rw [hderiv, hinv_uv]
      -- expand and cancel
      have hunit' : u * u⁻¹ = 1 := hunit
      have hvit' : v * v⁻¹ = 1 := hvit
      have h1 : (u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹) =
          PowerSeries.derivative v * v⁻¹ := by
        calc
          (u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹)
              = (u * u⁻¹) * (PowerSeries.derivative v * v⁻¹) := by ac_rfl
          _ = PowerSeries.derivative v * v⁻¹ := by rw [hunit, one_mul]
      have h2 : (v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹) =
          PowerSeries.derivative u * u⁻¹ := by
        calc
          (v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹)
              = (v * v⁻¹) * (PowerSeries.derivative u * u⁻¹) := by ac_rfl
          _ = PowerSeries.derivative u * u⁻¹ := by rw [hvit, one_mul]
      have hmain : PowerSeries.X * (u * PowerSeries.derivative v + v * PowerSeries.derivative u) *
            (v⁻¹ * u⁻¹) =
          PowerSeries.X * (PowerSeries.derivative u * u⁻¹) +
            PowerSeries.X * (PowerSeries.derivative v * v⁻¹) := by
        have hA : PowerSeries.X * (u * PowerSeries.derivative v + v * PowerSeries.derivative u) *
              (v⁻¹ * u⁻¹) =
            PowerSeries.X * ((u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹)) +
              PowerSeries.X * ((v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹)) := by ring
        rw [hA, h1, h2]
        ring
      rw [hmain]
      have hdu : PowerSeries.X * (PowerSeries.derivative u * u⁻¹) =
          PowerSeries.X * PowerSeries.derivative u * u⁻¹ := by ring
      have hdv : PowerSeries.X * (PowerSeries.derivative v * v⁻¹) =
          PowerSeries.X * PowerSeries.derivative v * v⁻¹ := by ring
      rw [hdu, hdv, hprod_s, ← logDeriv_factor_eq_rootLogTerm z hz]


lemma pow_series_coeff_zero_ne_zero_of_eval_zero_ne_zero (P : Polynomial ℂ)
    (hP0 : P.eval 0 ≠ 0) :
    PowerSeries.constantCoeff (P : PowerSeries ℂ) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coe_def,
    PowerSeries.coeff_mk]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0

lemma polynomial_coe_eq_C_mul_prod_roots (P : Polynomial ℂ) :
    (P : PowerSeries ℂ) =
      PowerSeries.C P.leadingCoeff *
        (P.roots.map (fun z => PowerSeries.X - PowerSeries.C z)).prod := by
  have hspl : P.Splits := IsAlgClosed.splits P
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hspl.natDegree_eq_card_roots.symm
  -- hfac : C lead * prod = P in Polynomial ℂ
  have hcoeprod :
      (((P.roots.map (fun a : ℂ => (Polynomial.X - Polynomial.C a : Polynomial ℂ))).prod :
          Polynomial ℂ) : PowerSeries ℂ) =
        (P.roots.map (fun z : ℂ => (PowerSeries.X - PowerSeries.C z : PowerSeries ℂ))).prod := by
    change Polynomial.coeToPowerSeries.ringHom
      (P.roots.map (fun a : ℂ => (Polynomial.X - Polynomial.C a : Polynomial ℂ))).prod = _
    rw [map_multiset_prod, Multiset.map_map]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro z hz
    simp
  calc
    (P : PowerSeries ℂ) =
        (Polynomial.C P.leadingCoeff *
          (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod : Polynomial ℂ) := by
            rw [hfac]
    _ = PowerSeries.C P.leadingCoeff *
          (P.roots.map (fun z => PowerSeries.X - PowerSeries.C z)).prod := by
            rw [Polynomial.coe_mul, Polynomial.coe_C, hcoeprod]

lemma logDeriv_polynomial_eq_roots (P : Polynomial ℂ) (hP0 : P.eval 0 ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (P : PowerSeries ℂ) * (P : PowerSeries ℂ)⁻¹ =
      (P.roots.map rootLogTerm).sum := by
  classical
  have hPne : P ≠ 0 := by
    intro h; subst h; simp at hP0
  have hroots_ne : ∀ z ∈ P.roots, z ≠ 0 := by
    intro z hz hz0
    have hroot : P.IsRoot z := (Polynomial.mem_roots hPne).mp hz
    subst hz0
    exact hP0 hroot
  obtain ⟨hconstF, hprod⟩ := logDeriv_prod_multiset P.roots hroots_ne
  let c : ℂ := P.leadingCoeff
  have hc : c ≠ 0 := by
    intro hc0
    have hPz : P = 0 := Polynomial.leadingCoeff_eq_zero.mp hc0
    exact hPne hPz
  have hcoeff_eq := polynomial_coe_eq_C_mul_prod_roots P
  let F : PowerSeries ℂ :=
    (P.roots.map (fun z => PowerSeries.X - PowerSeries.C z)).prod
  have hconstP : PowerSeries.constantCoeff (P : PowerSeries ℂ) ≠ 0 :=
    pow_series_coeff_zero_ne_zero_of_eval_zero_ne_zero P hP0
  rw [show (P : PowerSeries ℂ) = PowerSeries.C c * F from hcoeff_eq]
  have hderiv_mul : PowerSeries.derivative (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative F := by
    rw [Derivation.leibniz]
    simp
  rw [hderiv_mul]
  have hCinv : (PowerSeries.C c)⁻¹ = PowerSeries.C c⁻¹ := PowerSeries.C_inv c
  have hinv : (PowerSeries.C c * F)⁻¹ = F⁻¹ * PowerSeries.C c⁻¹ := by
    rw [PowerSeries.mul_inv_rev, hCinv]
  rw [hinv]
  have hCc : PowerSeries.C c * PowerSeries.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hmain : PowerSeries.X * (PowerSeries.C c * PowerSeries.derivative F) *
        (F⁻¹ * PowerSeries.C c⁻¹) =
      PowerSeries.X * PowerSeries.derivative F * F⁻¹ := by
    calc
      PowerSeries.X * (PowerSeries.C c * PowerSeries.derivative F) *
          (F⁻¹ * PowerSeries.C c⁻¹)
          = (PowerSeries.C c * PowerSeries.C c⁻¹) *
              (PowerSeries.X * PowerSeries.derivative F * F⁻¹) := by ring
      _ = PowerSeries.X * PowerSeries.derivative F * F⁻¹ := by rw [hCc, one_mul]
  rw [hmain]
  exact hprod


lemma logDeriv_mul_of_units (u v : ℂ⟦X⟧)
    (hu : PowerSeries.constantCoeff u ≠ 0)
    (hv : PowerSeries.constantCoeff v ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (u * v) * (u * v)⁻¹ =
      PowerSeries.X * PowerSeries.derivative u * u⁻¹ +
        PowerSeries.X * PowerSeries.derivative v * v⁻¹ := by
  have huv : PowerSeries.constantCoeff (u * v) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hu hv
  have hderiv : PowerSeries.derivative (u * v) =
      u * PowerSeries.derivative v + v * PowerSeries.derivative u := by
    rw [Derivation.leibniz]
    simp [smul_eq_mul]
  have hu1 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu
  have hv1 : v * v⁻¹ = 1 := PowerSeries.mul_inv_cancel v hv
  rw [hderiv, PowerSeries.mul_inv_rev]
  have h1 : (u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹) =
      PowerSeries.derivative v * v⁻¹ := by
    calc
      (u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹)
          = (u * u⁻¹) * (PowerSeries.derivative v * v⁻¹) := by ac_rfl
      _ = PowerSeries.derivative v * v⁻¹ := by rw [hu1, one_mul]
  have h2 : (v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹) =
      PowerSeries.derivative u * u⁻¹ := by
    calc
      (v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹)
          = (v * v⁻¹) * (PowerSeries.derivative u * u⁻¹) := by ac_rfl
      _ = PowerSeries.derivative u * u⁻¹ := by rw [hv1, one_mul]
  have hA : PowerSeries.X * (u * PowerSeries.derivative v + v * PowerSeries.derivative u) *
        (v⁻¹ * u⁻¹) =
      PowerSeries.X * ((u * PowerSeries.derivative v) * (v⁻¹ * u⁻¹)) +
        PowerSeries.X * ((v * PowerSeries.derivative u) * (v⁻¹ * u⁻¹)) := by ring
  rw [hA, h1, h2]
  ring

lemma logDeriv_const_mul (c : ℂ) (hc : c ≠ 0) (F : ℂ⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.C c * F) *
        (PowerSeries.C c * F)⁻¹ =
      PowerSeries.X * PowerSeries.derivative F * F⁻¹ := by
  have hCc : PowerSeries.constantCoeff (PowerSeries.C c) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C]
    simpa using hc
  have hderiv : PowerSeries.derivative (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative F := by
    rw [Derivation.leibniz]
    simp
  rw [hderiv, PowerSeries.mul_inv_rev, PowerSeries.C_inv]
  have hCc1 : PowerSeries.C c * PowerSeries.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hmain : PowerSeries.X * (PowerSeries.C c * PowerSeries.derivative F) *
        (F⁻¹ * PowerSeries.C c⁻¹) =
      PowerSeries.X * PowerSeries.derivative F * F⁻¹ := by
    calc
      PowerSeries.X * (PowerSeries.C c * PowerSeries.derivative F) *
          (F⁻¹ * PowerSeries.C c⁻¹)
          = (PowerSeries.C c * PowerSeries.C c⁻¹) *
              (PowerSeries.X * PowerSeries.derivative F * F⁻¹) := by ring
      _ = PowerSeries.X * PowerSeries.derivative F * F⁻¹ := by rw [hCc1, one_mul]
  exact hmain

lemma logDeriv_one_sub (z : ℂ) (hz : z ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C z * PowerSeries.X) *
        (1 - PowerSeries.C z * PowerSeries.X)⁻¹ =
      rootLogTerm z⁻¹ := by
  let c : ℂ := -z
  have hc : c ≠ 0 := neg_ne_zero.mpr hz
  have hzz : PowerSeries.C z * PowerSeries.C z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  have hfactor : 1 - PowerSeries.C z * PowerSeries.X =
      PowerSeries.C c * (PowerSeries.X - PowerSeries.C z⁻¹) := by
    simp [c, mul_sub]
    rw [hzz]
    ring
  rw [hfactor, logDeriv_const_mul c hc (PowerSeries.X - PowerSeries.C z⁻¹)]
  exact logDeriv_factor_eq_rootLogTerm z⁻¹ (inv_ne_zero hz)


lemma map_rat_derivative (f : ℚ⟦X⟧) :
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map]
  simp [map_mul]

lemma map_rat_inv (f : ℚ⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map (algebraMap ℚ ℂ) f⁻¹ =
      (PowerSeries.map (algebraMap ℚ ℂ) f)⁻¹ := by
  have hf0 : PowerSeries.coeff 0 f ≠ 0 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hmapf : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    intro h
    exact hf0 ((algebraMap ℚ ℂ).injective (by simpa using h))
  rw [PowerSeries.eq_inv_iff_mul_eq_one hmapf]
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]


lemma logDeriv_quotient_eq (Z D P E : ℂ⟦X⟧)
    (hZD : Z * D = P)
    (hZ : PowerSeries.constantCoeff Z ≠ 0)
    (hD : PowerSeries.constantCoeff D ≠ 0)
    (hZE : PowerSeries.X * PowerSeries.derivative Z = Z * E) :
    E = PowerSeries.X * PowerSeries.derivative P * P⁻¹ -
      PowerSeries.X * PowerSeries.derivative D * D⁻¹ := by
  have hP : PowerSeries.constantCoeff P ≠ 0 := by
    rw [← hZD, map_mul]
    exact mul_ne_zero hZ hD
  have hPinv : P⁻¹ = D⁻¹ * Z⁻¹ := by
    rw [← hZD, PowerSeries.mul_inv_rev]
  have hZPin : Z * P⁻¹ = D⁻¹ := by
    calc
      Z * P⁻¹ = Z * (D⁻¹ * Z⁻¹) := by rw [hPinv]
      _ = D⁻¹ * (Z * Z⁻¹) := by ring
      _ = D⁻¹ := by rw [PowerSeries.mul_inv_cancel Z hZ, mul_one]
  have hdP : PowerSeries.derivative P =
      Z * PowerSeries.derivative D + D * PowerSeries.derivative Z := by
    rw [← hZD, Derivation.leibniz]
    simp [smul_eq_mul]
  have hterm1 : PowerSeries.X * (Z * PowerSeries.derivative D) * P⁻¹ =
      PowerSeries.X * PowerSeries.derivative D * D⁻¹ := by
    calc
      PowerSeries.X * (Z * PowerSeries.derivative D) * P⁻¹
          = PowerSeries.X * PowerSeries.derivative D * (Z * P⁻¹) := by ring
      _ = PowerSeries.X * PowerSeries.derivative D * D⁻¹ := by rw [hZPin]
  have hterm2 : PowerSeries.X * (D * PowerSeries.derivative Z) * P⁻¹ = E := by
    calc
      PowerSeries.X * (D * PowerSeries.derivative Z) * P⁻¹
          = D * (PowerSeries.X * PowerSeries.derivative Z) * P⁻¹ := by ring
      _ = D * (Z * E) * P⁻¹ := by rw [hZE]
      _ = (Z * D) * E * P⁻¹ := by ring
      _ = P * E * P⁻¹ := by rw [hZD]
      _ = E * (P * P⁻¹) := by ring
      _ = E := by rw [PowerSeries.mul_inv_cancel P hP, mul_one]
  have hXP : PowerSeries.X * PowerSeries.derivative P * P⁻¹ =
      PowerSeries.X * PowerSeries.derivative D * D⁻¹ + E := by
    calc
      PowerSeries.X * PowerSeries.derivative P * P⁻¹
          = PowerSeries.X * (Z * PowerSeries.derivative D +
              D * PowerSeries.derivative Z) * P⁻¹ := by rw [hdP]
      _ = PowerSeries.X * (Z * PowerSeries.derivative D) * P⁻¹ +
            PowerSeries.X * (D * PowerSeries.derivative Z) * P⁻¹ := by ring
      _ = PowerSeries.X * PowerSeries.derivative D * D⁻¹ + E := by
            rw [hterm1, hterm2]
  rw [hXP]
  ring


lemma coeff_logDeriv_roots_succ (P : Polynomial ℂ) (hP0 : P.eval 0 ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (PowerSeries.X * PowerSeries.derivative (P : PowerSeries ℂ) * (P : PowerSeries ℂ)⁻¹) =
      -((P.roots.map (fun z => (z⁻¹) ^ (n + 1))).sum) := by
  rw [logDeriv_polynomial_eq_roots P hP0]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, map_add]
      rw [coeff_rootLogTerm_succ z n, ih]
      ring


lemma logDeriv_quadratic_denom (Q : ℂ) (hQ : Q ≠ 0) :
    PowerSeries.X * PowerSeries.derivative
        (((1 : ℂ⟦X⟧) - PowerSeries.X) * ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X)) *
      (((1 : ℂ⟦X⟧) - PowerSeries.X) * ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X))⁻¹ =
      rootLogTerm 1 + rootLogTerm Q⁻¹ := by
  have hu : PowerSeries.constantCoeff ((1 : ℂ⟦X⟧) - PowerSeries.X) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  have hv : PowerSeries.constantCoeff ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [logDeriv_mul_of_units ((1 : ℂ⟦X⟧) - PowerSeries.X)
    ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X) hu hv]
  have h1 : PowerSeries.X * PowerSeries.derivative ((1 : ℂ⟦X⟧) - PowerSeries.X) *
        ((1 : ℂ⟦X⟧) - PowerSeries.X)⁻¹ = rootLogTerm 1 := by
    simpa using logDeriv_one_sub 1 one_ne_zero
  have h2 : PowerSeries.X * PowerSeries.derivative ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X) *
        ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X)⁻¹ = rootLogTerm Q⁻¹ := by
    exact logDeriv_one_sub Q hQ
  rw [h1, h2]

lemma coeff_rootLogTerm_add_denom_succ (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1)
      (PowerSeries.X * PowerSeries.derivative
          (((1 : ℂ⟦X⟧) - PowerSeries.X) * ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X)) *
        (((1 : ℂ⟦X⟧) - PowerSeries.X) * ((1 : ℂ⟦X⟧) - PowerSeries.C Q * PowerSeries.X))⁻¹) =
      - (1 + Q ^ (n + 1)) := by
  rw [logDeriv_quadratic_denom Q hQ]
  simp only [map_add, coeff_rootLogTerm_succ]
  have hQinv : (Q⁻¹)⁻¹ = Q := inv_inv Q
  rw [hQinv]
  ring

lemma constantCoeff_coe_eq_eval_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries.constantCoeff (P : PowerSeries R) = P.eval 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

lemma zeta_logDerivCoeff_eq_roots
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (_hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (n : ℕ) :
    (logDerivCoeffNat (k := k) (F := F) (n + 1) : ℂ) =
      (1 : ℂ) + (Nat.card k : ℂ) ^ (n + 1) -
        ((P.map (algebraMap ℚ ℂ)).roots.map (fun z => (z⁻¹) ^ (n + 1))).sum := by
  classical
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let M : ℚ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map φ
  have hP' : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) 1 : PowerSeries ℚ) = (P : PowerSeries ℚ) := by
    rw [hdeg] at hP
    exact hP
  let Zq : ℚ⟦X⟧ := curveZetaSeries k F
  let Dq : ℚ⟦X⟧ := (zetaDenominator (Nat.card k : ℚ) 1 : PowerSeries ℚ)
  let Eq : ℚ⟦X⟧ := eulerLogDeriv (k := k) (F := F)
  let Qc : ℂ := Nat.card k
  have hQnat : 0 < Nat.card k := by
    have := Finite.one_lt_card (α := k)
    omega
  have hQc : Qc ≠ 0 := by
    dsimp [Qc]
    exact_mod_cast Nat.ne_of_gt hQnat
  have hP'' : Zq * Dq = (P : PowerSeries ℚ) := hP'
  have hmapP : M (P : PowerSeries ℚ) = ((P.map φ : Polynomial ℂ) : PowerSeries ℂ) := by
    dsimp [M]
    exact (Polynomial.polynomial_map_coe (φ := φ) (f := P)).symm
  have hmapD : M Dq = ((1 : ℂ⟦X⟧) - PowerSeries.X) *
      ((1 : ℂ⟦X⟧) - PowerSeries.C Qc * PowerSeries.X) := by
    have hpoly : Polynomial.map φ (zetaDenominator (Nat.card k : ℚ) 1) =
        (1 - Polynomial.X) *
          (1 - Polynomial.C (Nat.card k : ℂ) * Polynomial.X) := by
      rw [zetaDenominator_def]
      simp [φ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_X]
    calc
      M Dq = ((Polynomial.map φ (zetaDenominator (Nat.card k : ℚ) 1) : Polynomial ℂ) :
          PowerSeries ℂ) := by
        exact (Polynomial.polynomial_map_coe (φ := φ)
          (f := zetaDenominator (Nat.card k : ℚ) 1)).symm
      _ = (((1 - Polynomial.X) *
            (1 - Polynomial.C (Nat.card k : ℂ) * Polynomial.X) : Polynomial ℂ) :
              PowerSeries ℂ) := by rw [hpoly]
      _ = ((1 : ℂ⟦X⟧) - PowerSeries.X) *
            ((1 : ℂ⟦X⟧) - PowerSeries.C Qc * PowerSeries.X) := by
        dsimp [Qc]
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
          Polynomial.coe_C]
  have hZDmap : M Zq * M Dq = M (P : PowerSeries ℚ) := by
    rw [← map_mul, hP'']
  have hZc_const : PowerSeries.constantCoeff (M Zq) ≠ 0 := by
    dsimp [M]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    have hZ0 : PowerSeries.coeff 0 Zq = 1 := by
      dsimp [Zq]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_curveZetaSeries hF
    simp [hZ0]
  have hDc_const : PowerSeries.constantCoeff (M Dq) ≠ 0 := by
    rw [hmapD]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  have hPc_const : PowerSeries.constantCoeff (M (P : PowerSeries ℚ)) ≠ 0 := by
    rw [← hZDmap, map_mul]
    exact mul_ne_zero hZc_const hDc_const
  have hPc0 : (P.map φ).eval 0 ≠ 0 := by
    have h := hPc_const
    rw [hmapP] at h
    rwa [constantCoeff_coe_eq_eval_zero] at h
  have hZE : PowerSeries.X * PowerSeries.derivative (M Zq) = M Zq * M Eq := by
    dsimp [M, Zq, Eq]
    change PowerSeries.X * PowerSeries.derivative
        (PowerSeries.map (algebraMap ℚ ℂ) (curveZetaSeries k F)) =
      PowerSeries.map (algebraMap ℚ ℂ) (curveZetaSeries k F) *
        PowerSeries.map (algebraMap ℚ ℂ) (eulerLogDeriv (k := k) (F := F))
    rw [← map_rat_derivative]
    have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
      (X_mul_derivative_zetaSeries_eq (k := k) (F := F) hF)
    simpa [map_mul] using h
  have hquot := logDeriv_quotient_eq (M Zq) (M Dq) (M (P : PowerSeries ℚ)) (M Eq)
    hZDmap hZc_const hDc_const hZE
  have hcoeff := congrArg (fun f : ℂ⟦X⟧ => PowerSeries.coeff (n + 1) f) hquot
  -- LHS coefficient
  have hL : PowerSeries.coeff (n + 1) (M Eq) =
      (logDerivCoeffNat (k := k) (F := F) (n + 1) : ℂ) := by
    change PowerSeries.coeff (n + 1)
      (PowerSeries.map (algebraMap ℚ ℂ) (eulerLogDeriv (k := k) (F := F))) = _
    rw [PowerSeries.coeff_map, coeff_eulerLogDeriv]
    simp
  -- RHS first term, using Pc
  have hright1 : PowerSeries.coeff (n + 1)
      (PowerSeries.X * PowerSeries.derivative (M (P : PowerSeries ℚ)) *
        (M (P : PowerSeries ℚ))⁻¹) =
      -(((P.map φ).roots.map (fun z => (z⁻¹) ^ (n + 1))).sum) := by
    rw [hmapP]
    exact coeff_logDeriv_roots_succ (P.map φ) hPc0 n
  have hright2 : PowerSeries.coeff (n + 1)
      (PowerSeries.X * PowerSeries.derivative (M Dq) * (M Dq)⁻¹) =
      -((1 : ℂ) + Qc ^ (n + 1)) := by
    rw [hmapD]
    exact coeff_rootLogTerm_add_denom_succ Qc hQc n
  rw [map_sub, hright1, hright2] at hcoeff
  rw [hL] at hcoeff
  dsimp [Qc] at hcoeff ⊢
  rw [hcoeff]
  ring


lemma multiset_sum_map_eq_fin_sum (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum = ∑ i : Fin s.toList.length, f (s.toList.get i) := by
  have h1 : (s.map f).sum = (s.toList.map f).sum := by
    conv_lhs => rw [← Multiset.coe_toList s]
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [h1]
  conv_lhs => rw [← List.ofFn_get s.toList]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl


lemma eval_zero_eq_one_of_curveZeta_rational
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) [Finite k]
    (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ)) :
    P.eval 0 = 1 := by
  have hDc : PowerSeries.constantCoeff
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) = 1 := by
    rw [hdeg]
    simp [zetaDenominator_def]
  have h := congrArg PowerSeries.constantCoeff hP
  simp only [map_mul, constantCoeff_curveZetaSeries hF, hDc, mul_one] at h
  rw [← constantCoeff_coe_eq_eval_zero P]
  exact h.symm


lemma norm_z_le_one_of_root_norm
    (Q : ℝ) (hQ0 : 0 < Q) (ρ : ℂ) (hρ : Q⁻¹ ≤ ‖ρ‖) :
    ‖((Q : ℂ) * ρ)⁻¹‖ ≤ 1 := by
  have hpos : 0 < ‖ρ‖ := lt_of_lt_of_le (inv_pos.mpr hQ0) hρ
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hmul : (1 : ℝ) ≤ Q * ‖ρ‖ := by
    have := mul_le_mul_of_nonneg_left hρ hQ0.le
    rwa [mul_inv_cancel₀ hQ0.ne'] at this
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0]
  exact inv_le_one_of_one_le₀ hmul

lemma zeta_phase_relation (Q : ℂ) (n : ℕ) (ρ : ℂ) :
    ((Q * ρ)⁻¹) ^ n = (ρ⁻¹) ^ n / Q ^ n := by
  rw [mul_inv_rev, mul_pow, div_eq_mul_inv, ← inv_pow]

theorem exists_cofinal_logDerivCoeff_ge_half
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (r : ℕ) (hr : 0 < r)
    (hphase : ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots,
      ((Nat.card k : ℂ) * z)⁻¹ ^ r ≠ 1)
    (j₀ : ℕ) :
    ∃ j ≥ j₀, ((Nat.card k : ℝ) ^ (1 + r * j)) / 2 ≤
      (logDerivCoeffNat (k := k) (F := F) (1 + r * j) : ℝ) := by
  classical
  let Qc : ℂ := Nat.card k
  let Qr : ℝ := Nat.card k
  have hcard1 : 1 < Nat.card k := Finite.one_lt_card (α := k)
  have hQr1 : 1 < Qr := by dsimp [Qr]; exact_mod_cast hcard1
  have hQr0 : 0 < Qr := by linarith
  have hQc_ne : Qc ≠ 0 := by
    dsimp [Qc]
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hcard1))
  let Pc : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hP0 : P.eval 0 = 1 := eval_zero_eq_one_of_curveZeta_rational hF hdeg P hP
  have hPc0 : Pc.eval 0 ≠ 0 := by
    dsimp [Pc]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hP0]
    norm_num
  have hPc_ne : Pc ≠ 0 := by
    intro h
    rw [h] at hPc0
    simp at hPc0
  let ι := Fin Pc.roots.toList.length
  let z : ι → ℂ := fun i => (Qc * Pc.roots.toList.get i)⁻¹
  have hroot_mem : ∀ i : ι, Pc.roots.toList.get i ∈ Pc.roots := by
    intro i
    have hlist : Pc.roots.toList.get i ∈ Pc.roots.toList := List.get_mem Pc.roots.toList i
    exact Multiset.mem_toList.mp hlist
  have hroot_norm : ∀ i : ι, Qr⁻¹ ≤ ‖Pc.roots.toList.get i‖ := by
    intro i
    have hmem := hroot_mem i
    have heval : Pc.eval (Pc.roots.toList.get i) = 0 :=
      (Polynomial.mem_roots hPc_ne).mp hmem
    have h := curveZetaSeries_root_norm_ge hF hex P hP heval
    simpa [Qr] using h
  have hz : ∀ i : ι, ‖z i‖ ≤ 1 := by
    intro i
    dsimp [z]
    exact norm_z_le_one_of_root_norm Qr hQr0 (Pc.roots.toList.get i) (hroot_norm i)
  have hne : ∀ i : ι, z i ^ r ≠ 1 := by
    intro i
    dsimp [z, Qc]
    exact hphase (Pc.roots.toList.get i) (hroot_mem i)
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 1 + Qr⁻¹ ^ 0 - ∑ i : ι, (z i ^ 0).re
    else (logDerivCoeffNat (k := k) (F := F) n : ℝ) / Qr ^ n
  have hu : ∀ n : ℕ, u n = 1 + Qr⁻¹ ^ n - ∑ i : ι, (z i ^ n).re := by
    intro n
    cases n with
    | zero => simp [u]
    | succ m =>
      dsimp [u]
      have hcoeff := zeta_logDerivCoeff_eq_roots hF hex hdeg P hP m
      have hsum_div : ((Pc.roots.map (fun ρ => (ρ⁻¹) ^ (m + 1))).sum) / Qc ^ (m + 1) =
          ∑ i : ι, z i ^ (m + 1) := by
        rw [multiset_sum_map_eq_fin_sum Pc.roots (fun ρ => (ρ⁻¹) ^ (m + 1))]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        exact (zeta_phase_relation Qc (m + 1) (Pc.roots.toList.get i)).symm
      have hcoeff' : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) =
          (1 : ℂ) + Qc ^ (m + 1) -
            ((Pc.roots.map (fun ρ => (ρ⁻¹) ^ (m + 1))).sum) := by
        simpa [Pc, Qc] using hcoeff
      have hcomplex : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) / Qc ^ (m + 1) =
          (1 : ℂ) + (Qc ^ (m + 1))⁻¹ - ∑ i : ι, z i ^ (m + 1) := by
        rw [hcoeff']
        have hQpow : Qc ^ (m + 1) ≠ 0 := pow_ne_zero _ hQc_ne
        rw [← hsum_div]
        field_simp [hQpow]
        ring
      -- convert to real parts
      have hQcast : Qc = (Qr : ℂ) := by simp [Qc, Qr]
      have hcast_div : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) / Qc ^ (m + 1) =
          (((logDerivCoeffNat (k := k) (F := F) (m + 1) : ℝ) / Qr ^ (m + 1) : ℝ) : ℂ) := by
        rw [hQcast]
        simp [Complex.ofReal_div, Complex.ofReal_pow]
      have hreal := congrArg Complex.re hcomplex
      rw [hcast_div, Complex.ofReal_re] at hreal
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re,
        Complex.re_sum] at hreal
      -- inverse real part
      have hinv_re : ((Qc ^ (m + 1))⁻¹).re = (Qr⁻¹) ^ (m + 1) := by
        rw [hQcast]
        have : ((Qr : ℂ) ^ (m + 1))⁻¹ = (((Qr⁻¹) ^ (m + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
          congr 1
          rw [inv_pow]
        rw [this, Complex.ofReal_re]
      rw [hinv_re] at hreal
      exact hreal
  obtain ⟨j, hj, hjhalf⟩ := exists_half_le_zeta_progression (s := (Finset.univ : Finset ι))
    (z := z) (q := Qr) (hq := hQr1) (d := r) (hd := hr)
    (hz := by intro i _; exact hz i)
    (hne := by intro i _; exact hne i)
    (hu := by
      intro n
      simpa using hu n)
    (j₀ := j₀)
  refine ⟨j, hj, ?_⟩
  have hnpos : 1 + r * j ≠ 0 := by omega
  have huval : u (1 + r * j) =
      (logDerivCoeffNat (k := k) (F := F) (1 + r * j) : ℝ) / Qr ^ (1 + r * j) := by
    dsimp [u]
    rw [ite_eq_right hnpos]
  rw [huval] at hjhalf
  have hQpowpos : 0 < Qr ^ (1 + r * j) := pow_pos hQr0 _
  calc
    Qr ^ (1 + r * j) / 2 = Qr ^ (1 + r * j) * (1 / 2 : ℝ) := by ring
    _ ≤ Qr ^ (1 + r * j) *
          ((logDerivCoeffNat (k := k) (F := F) (1 + r * j) : ℝ) / Qr ^ (1 + r * j)) :=
        mul_le_mul_of_nonneg_left hjhalf (le_of_lt hQpowpos)
    _ = (logDerivCoeffNat (k := k) (F := F) (1 + r * j) : ℝ) := by
        field_simp [hQpowpos.ne']

