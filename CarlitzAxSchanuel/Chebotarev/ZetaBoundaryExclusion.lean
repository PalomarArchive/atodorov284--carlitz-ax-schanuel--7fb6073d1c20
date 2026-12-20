module

public import CarlitzAxSchanuel.Chebotarev.ZetaBaseChange
public import CarlitzAxSchanuel.Chebotarev.ZetaSpectral
public import CarlitzAxSchanuel.Chebotarev.DegreeIndex
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # Boundary-root exclusion for the curve zeta function (Z02b)

We prove the multiset uniqueness result for inverse power sums, identify the numerator roots
under a finite constant extension, and derive the boundary phase exclusion used by Z04a:
if a reciprocal root of `P` has normalized phase an `m`-th root of unity, then its `m`-th power
becomes the pole `Q'⁻¹` of the numerator after a degree-`m` constant extension, contradicting
the nonvanishing of `P'` at the principal pole. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology


/-- Existence of a constant extension of any prescribed finite degree `n`: take the splitting
field of `X ^ (|k|^n) - X` inside an algebraic closure of `F`. -/
theorem exists_constantExtension_degree
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]
    (n : ℕ) [NeZero n] :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Module.finrank k k' = n ∧
        TauCeti.constantCompositum F k' F' = ⊤ := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let f : Polynomial k := Polynomial.X ^ (Nat.card k ^ n) - Polynomial.X
  obtain ⟨F', k', hfin, hnorm, hsplit, hsplitfield, htop⟩ :=
    TauCeti.exists_finiteDimensional_normal_splits_constantCompositum_eq_top
      (k := k) (F := F) f
  refine ⟨F', k', hfin, ?_, htop⟩
  let E := FiniteField.Extension k p n
  let e1 : k' ≃ₐ[k] Polynomial.SplittingField f :=
    Polynomial.IsSplittingField.algEquiv (K := k) (L := k') f
  let e2 : E ≃ₐ[k] Polynomial.SplittingField f :=
    Polynomial.IsSplittingField.algEquiv (K := k) (L := E) f
  have h1 : Module.finrank k k' = Module.finrank k E :=
    (e1.trans e2.symm).toLinearEquiv.finrank_eq
  rw [h1, FiniteField.finrank_extension]

/-- Degree index is preserved under a finite separable constant extension. -/
theorem degreeIndex_eq_one_of_constantCompositum_eq_top
    {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [FiniteDimensional k k'] (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hdeg : degreeIndex hF = 1) :
    degreeIndex (hF.of_constantCompositum_eq_top hcomp) = 1 := by
  classical
  haveI : FiniteDimensional F F' :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  haveI : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  haveI : Finite k' := Module.finite_of_finite k
  haveI : PerfectField k := inferInstance
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  haveI : Algebra.IsSeparable k k' := inferInstance
  haveI : ∀ P : TauCeti.Place k F,
      Finite {P' : TauCeti.Place k' F' // P'.restrict k F = P} :=
    fun P => TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  rw [degreeIndex_eq_one_iff_range_eq_top] at hdeg ⊢
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (TauCeti.Divisor.degreeClass hF).range := by
    rw [hdeg]; trivial
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective C
  rw [TauCeti.Divisor.degreeClass_divisorClass] at hC
  refine ⟨(TauCeti.Place.orderSystem hF').divisorClass
    (TauCeti.Divisor.conorm k' F' D), ?_⟩
  rw [TauCeti.Divisor.degreeClass_divisorClass,
    TauCeti.Divisor.degree_conorm_of_constantCompositum_eq_top hF hex hcomp D, hC]



/-- **All logarithmic-derivative coefficients transform by the degree** under a finite
constant extension. This extends `ZetaBaseChange.logDerivCoeffNat_constantExtension` from one
further extension to every coefficient by constructing the required further extension. -/
theorem logDerivCoeffNat_constantExtension_all
    {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k] [Finite k'] [FiniteDimensional k k']
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (m : ℕ) (hm : Module.finrank k k' = m) :
    ∀ n : ℕ, 0 < n →
      logDerivCoeffNat (k := k') (F := F') n =
        logDerivCoeffNat (k := k) (F := F) (m * n) := by
  intro n hn
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F'', k'', hfin'', hrank'', htop''⟩ :=
    exists_constantExtension_degree (k := k') (F := F') n
  -- structure maps from the lower constants and function field to the iterated compositum
  letI : Algebra k k'' :=
    ((algebraMap k' k'').comp (algebraMap k k')).toAlgebra
  letI : Algebra k F'' :=
    ((algebraMap F' F'').comp (algebraMap k F')).toAlgebra
  letI : Algebra F F'' :=
    ((algebraMap F' F'').comp (algebraMap F F')).toAlgebra
  haveI : IsScalarTower k k' k'' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Finite k'' := Module.finite_of_finite k'
  haveI : IsScalarTower F F' F'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k F F'' := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change (algebraMap F' F'') (algebraMap k F' c) =
      (algebraMap F' F'') (algebraMap F F' (algebraMap k F c))
    rw [IsScalarTower.algebraMap_apply k F F']
  haveI : IsScalarTower k k'' F'' := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change (algebraMap F' F'') (algebraMap k F' c) =
      (algebraMap k'' F'') (algebraMap k k'' c)
    rw [IsScalarTower.algebraMap_apply k k' F']
    have hkm : algebraMap k k'' c = algebraMap k' k'' (algebraMap k k' c) := rfl
    rw [hkm]
    apply Subtype.ext
    simp only [IntermediateField.coe_algebraMap_apply]
    rw [← IsScalarTower.algebraMap_apply k' F' (AlgebraicClosure F')]
    rfl
  have hcomp'' : TauCeti.constantCompositum F k'' F'' = ⊤ := by
    apply TauCeti.constantCompositum_tower_eq_top hcomp htop''
  have h1 := logDerivCoeffNat_constantExtension (k := k) (F := F)
    (k' := k') (F' := F') (k'' := k'') (F'' := F'')
    hF hex hcomp htop'' m n hm hrank''
  exact h1

/-- Coefficient of the sum of root logarithms. -/
lemma coeff_sum_rootLogTerm_succ (s : Multiset ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((s.map rootLogTerm).sum) =
      -((s.map (fun z => (z⁻¹) ^ (n + 1))).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, coeff_rootLogTerm_succ]
    simp [add_comm]

/-- The constant coefficient of a sum of root logarithms vanishes. -/
lemma coeff_zero_sum_rootLogTerm (s : Multiset ℂ) :
    PowerSeries.coeff 0 ((s.map rootLogTerm).sum) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, coeff_rootLogTerm_zero, ih, zero_add]

/-- If two finite multisets of nonzero complex numbers have the same inverse power sums for all
positive exponents, they are equal. -/
lemma multiset_eq_of_inv_pow_sum_eq {s t : Multiset ℂ}
    (hs : ∀ z ∈ s, z ≠ 0) (ht : ∀ z ∈ t, z ≠ 0)
    (hpow : ∀ n : ℕ, 0 < n →
      (s.map (fun z => (z⁻¹) ^ n)).sum = (t.map (fun z => (z⁻¹) ^ n)).sum) :
    s = t := by
  classical
  let Fs : Polynomial ℂ := (s.map fun z => Polynomial.X - Polynomial.C z).prod
  let Ft : Polynomial ℂ := (t.map fun z => Polynomial.X - Polynomial.C z).prod
  have hFs_monic : Fs.Monic := by
    dsimp [Fs]
    exact Polynomial.monic_multisetProd_X_sub_C s
  have hFt_monic : Ft.Monic := by
    dsimp [Ft]
    exact Polynomial.monic_multisetProd_X_sub_C t
  have hFs_const : Fs.eval 0 ≠ 0 := by
    dsimp [Fs]
    rw [Polynomial.eval_multiset_prod]
    rw [Multiset.map_map]
    change ((s.map (fun z => (Polynomial.X - Polynomial.C z : Polynomial ℂ).eval 0)).prod ≠ 0)
    have hm : (s.map (fun z => (Polynomial.X - Polynomial.C z : Polynomial ℂ).eval 0)) =
        s.map (fun z => -z) := by
      apply Multiset.map_congr rfl
      intro z hz
      simp
    rw [hm]
    exact Multiset.prod_ne_zero (by
      intro h0
      obtain ⟨z, hz, hzeq⟩ := Multiset.mem_map.mp h0
      exact hs z hz (neg_eq_zero.mp hzeq))
  have hFt_const : Ft.eval 0 ≠ 0 := by
    dsimp [Ft]
    rw [Polynomial.eval_multiset_prod]
    rw [Multiset.map_map]
    change ((t.map (fun z => (Polynomial.X - Polynomial.C z : Polynomial ℂ).eval 0)).prod ≠ 0)
    have hm : (t.map (fun z => (Polynomial.X - Polynomial.C z : Polynomial ℂ).eval 0)) =
        t.map (fun z => -z) := by
      apply Multiset.map_congr rfl
      intro z hz
      simp
    rw [hm]
    exact Multiset.prod_ne_zero (by
      intro h0
      obtain ⟨z, hz, hzeq⟩ := Multiset.mem_map.mp h0
      exact ht z hz (neg_eq_zero.mp hzeq))
  have hS : ((s.map rootLogTerm).sum) = ((t.map rootLogTerm).sum) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      rw [coeff_zero_sum_rootLogTerm s, coeff_zero_sum_rootLogTerm t]
    | succ n =>
      rw [coeff_sum_rootLogTerm_succ, coeff_sum_rootLogTerm_succ]
      rw [hpow (n + 1) (Nat.succ_pos n)]
  have hFsPS : (Fs : ℂ⟦X⟧) =
      (s.map (fun z => PowerSeries.X - PowerSeries.C z)).prod := by
    dsimp [Fs]
    change Polynomial.coeToPowerSeries.ringHom
      (s.map (fun z => Polynomial.X - Polynomial.C z)).prod = _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    simp
  have hFtPS : (Ft : ℂ⟦X⟧) =
      (t.map (fun z => PowerSeries.X - PowerSeries.C z)).prod := by
    dsimp [Ft]
    change Polynomial.coeToPowerSeries.ringHom
      (t.map (fun z => Polynomial.X - Polynomial.C z)).prod = _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    simp
  have hconst_s : PowerSeries.constantCoeff (Fs : ℂ⟦X⟧) ≠ 0 :=
    pow_series_coeff_zero_ne_zero_of_eval_zero_ne_zero Fs hFs_const
  have hconst_t : PowerSeries.constantCoeff (Ft : ℂ⟦X⟧) ≠ 0 :=
    pow_series_coeff_zero_ne_zero_of_eval_zero_ne_zero Ft hFt_const
  let S : ℂ⟦X⟧ := (s.map rootLogTerm).sum
  have hlog_s : PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧) *
      (Fs : ℂ⟦X⟧)⁻¹ = S := by
    have h := (logDeriv_prod_multiset s hs).2
    dsimp [S]
    rw [hFsPS]
    exact h
  have hlog_t : PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧) *
      (Ft : ℂ⟦X⟧)⁻¹ = S := by
    have h := (logDeriv_prod_multiset t ht).2
    dsimp [S]
    rw [hS, hFtPS]
    exact h
  have hFs_diff : PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧) =
      S * (Fs : ℂ⟦X⟧) := by
    calc
      PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧)
          = (PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧)) * 1 := by rw [mul_one]
      _ = (PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧)) *
            ((Fs : ℂ⟦X⟧)⁻¹ * (Fs : ℂ⟦X⟧)) := by
              rw [PowerSeries.inv_mul_cancel (Fs : ℂ⟦X⟧) hconst_s]
      _ = ((PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧)) *
            (Fs : ℂ⟦X⟧)⁻¹) * (Fs : ℂ⟦X⟧) := by ring
      _ = S * (Fs : ℂ⟦X⟧) := by rw [hlog_s]
  have hFt_diff : PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧) =
      S * (Ft : ℂ⟦X⟧) := by
    calc
      PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧)
          = (PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧)) * 1 := by rw [mul_one]
      _ = (PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧)) *
            ((Ft : ℂ⟦X⟧)⁻¹ * (Ft : ℂ⟦X⟧)) := by
              rw [PowerSeries.inv_mul_cancel (Ft : ℂ⟦X⟧) hconst_t]
      _ = ((PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧)) *
            (Ft : ℂ⟦X⟧)⁻¹) * (Ft : ℂ⟦X⟧) := by ring
      _ = S * (Ft : ℂ⟦X⟧) := by rw [hlog_t]
  let fs0 : ℂ := Fs.eval 0
  let ft0 : ℂ := Ft.eval 0
  let U : ℂ⟦X⟧ := PowerSeries.C ft0 * (Fs : ℂ⟦X⟧) -
    PowerSeries.C fs0 * (Ft : ℂ⟦X⟧)
  have hU_diff : PowerSeries.X * PowerSeries.derivative U = S * U := by
    dsimp [U]
    rw [map_sub]
    have h1 : PowerSeries.derivative (PowerSeries.C ft0 * (Fs : ℂ⟦X⟧)) =
        PowerSeries.C ft0 * PowerSeries.derivative (Fs : ℂ⟦X⟧) := by
      rw [Derivation.leibniz]
      simp
    have h2 : PowerSeries.derivative (PowerSeries.C fs0 * (Ft : ℂ⟦X⟧)) =
        PowerSeries.C fs0 * PowerSeries.derivative (Ft : ℂ⟦X⟧) := by
      rw [Derivation.leibniz]
      simp
    rw [h1, h2]
    calc
      PowerSeries.X * (PowerSeries.C ft0 * PowerSeries.derivative (Fs : ℂ⟦X⟧) -
          PowerSeries.C fs0 * PowerSeries.derivative (Ft : ℂ⟦X⟧))
          = PowerSeries.C ft0 *
              (PowerSeries.X * PowerSeries.derivative (Fs : ℂ⟦X⟧)) -
            PowerSeries.C fs0 *
              (PowerSeries.X * PowerSeries.derivative (Ft : ℂ⟦X⟧)) := by ring
      _ = PowerSeries.C ft0 * (S * (Fs : ℂ⟦X⟧)) -
            PowerSeries.C fs0 * (S * (Ft : ℂ⟦X⟧)) := by
              rw [hFs_diff, hFt_diff]
      _ = S * (PowerSeries.C ft0 * (Fs : ℂ⟦X⟧) -
            PowerSeries.C fs0 * (Ft : ℂ⟦X⟧)) := by ring
  have hU0 : PowerSeries.coeff 0 U = 0 := by
    dsimp [U, fs0, ft0]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      Polynomial.coeff_coe, Polynomial.coeff_coe]
    simp [Polynomial.coeff_zero_eq_eval_zero]
    ring
  have hUzero : U = 0 := by
    apply PowerSeries.ext
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact hU0
      | succ n =>
        have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hU_diff
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_mul] at hcoeff
        have hRH : (∑ x ∈ Finset.antidiagonal (n + 1),
            PowerSeries.coeff x.1 S * PowerSeries.coeff x.2 U) = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨i, j⟩ hij
          rw [Finset.mem_antidiagonal] at hij
          by_cases hi : i = 0
          · subst i
            have hS0 : PowerSeries.coeff 0 S = 0 := by
              dsimp [S]
              exact coeff_zero_sum_rootLogTerm s
            simp [hS0]
          · have hj : j < n + 1 := by omega
            have hUj : PowerSeries.coeff j U = 0 := ih j hj
            simp [hUj]
        rw [hRH] at hcoeff
        have hcast : (n : ℂ) + 1 ≠ 0 := by
          have hnat : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero n
          simpa [Nat.cast_add] using hnat
        have hzero : PowerSeries.coeff (n + 1) U = 0 :=
          (mul_eq_zero.mp hcoeff).resolve_right hcast
        simpa using hzero
  have hscaled : PowerSeries.C ft0 * (Fs : ℂ⟦X⟧) =
      PowerSeries.C fs0 * (Ft : ℂ⟦X⟧) := by
    have hsub : PowerSeries.C ft0 * (Fs : ℂ⟦X⟧) -
        PowerSeries.C fs0 * (Ft : ℂ⟦X⟧) = 0 := by
      simpa [U] using hUzero
    exact sub_eq_zero.mp hsub
  have hpoly_scaled : Polynomial.C ft0 * Fs = Polynomial.C fs0 * Ft := by
    apply Polynomial.coe_injective
    simpa [Polynomial.coe_C, Polynomial.coe_mul] using hscaled
  have hft0 : ft0 ≠ 0 := by simpa [ft0] using hFt_const
  have hfs0 : fs0 ≠ 0 := by simpa [fs0] using hFs_const
  have hlead := congrArg Polynomial.leadingCoeff hpoly_scaled
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C,
    hFs_monic.leadingCoeff, hFt_monic.leadingCoeff, mul_one, mul_one] at hlead
  have hFsFt : Fs = Ft := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hft0)
    rw [hpoly_scaled, hlead]
  calc
    s = Fs.roots := (Polynomial.roots_multiset_prod_X_sub_C s).symm
    _ = Ft.roots := by rw [hFsFt]
    _ = t := Polynomial.roots_multiset_prod_X_sub_C t

/-- **Root transformation under a finite constant extension.** Assuming the logarithmic
derivative coefficients of `F'` at degree `n` equal those of `F` at degree `m n`, the numerator
roots of `F'` are the `m`-th powers of the numerator roots of `F`. -/
theorem roots_map_pow_eq_of_constantExtension
    {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k] [Finite k'] [FiniteDimensional k k']
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : degreeIndex hF = 1)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hdeg' : degreeIndex (hF.of_constantCompositum_eq_top hcomp) = 1)
    (P P' : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (hP' : curveZetaSeries k' F' *
      (zetaDenominator (Nat.card k' : ℚ)
        (degreeIndex (hF.of_constantCompositum_eq_top hcomp)) : PowerSeries ℚ) =
          (P' : PowerSeries ℚ))
    (m : ℕ) (hm : Module.finrank k k' = m)
    (hcoeff : ∀ n : ℕ, 0 < n →
      logDerivCoeffNat (k := k') (F := F') n =
        logDerivCoeffNat (k := k) (F := F) (m * n)) :
    (P'.map (algebraMap ℚ ℂ)).roots =
      ((P.map (algebraMap ℚ ℂ)).roots.map (· ^ m)) := by
  classical
  let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  let hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp
  have hmpos : 0 < m := by
    rw [← hm]; exact Module.finrank_pos
  have hQ' : Nat.card k' = Nat.card k ^ m := by
    rw [← hm, Module.natCard_eq_pow_finrank (K := k) (V := k')]
  have hP0 : P.eval 0 = 1 :=
    eval_zero_eq_one_of_curveZeta_rational hF hdeg P hP
  have hP'0 : P'.eval 0 = 1 :=
    eval_zero_eq_one_of_curveZeta_rational hF' hdeg' P' hP'
  let Pc : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  let P'c : Polynomial ℂ := P'.map (algebraMap ℚ ℂ)
  have hPc0 : Pc.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Pc]
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, hP0]
    simp
  have hP'c0 : P'c.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp [P'c]
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, hP'0]
    simp
  have hPc_ne : Pc ≠ 0 := by
    intro h
    rw [h] at hPc0
    simp at hPc0
  have hroots_ne_s : ∀ z ∈ Pc.roots, z ≠ 0 := by
    intro z hz hz0
    subst hz0
    have := (Polynomial.mem_roots hPc_ne).mp hz
    exact hPc0 (by simpa [Polynomial.IsRoot] using this)
  have hP'c_ne : P'c ≠ 0 := by
    intro h
    rw [h] at hP'c0
    simp at hP'c0
  have hroots_ne_P' : ∀ z ∈ P'c.roots, z ≠ 0 := by
    intro z hz hz0
    subst hz0
    have := (Polynomial.mem_roots hP'c_ne).mp hz
    exact hP'c0 (by simpa [Polynomial.IsRoot] using this)
  have hroots_ne_t : ∀ z ∈ Pc.roots.map (· ^ m), z ≠ 0 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact pow_ne_zero m (hroots_ne_s y hy)
  have hroot_pow : ∀ n : ℕ, 0 < n →
      ((P'c.roots.map (fun z => (z⁻¹) ^ n)).sum) =
        ((Pc.roots.map (· ^ m)).map (fun z => (z⁻¹) ^ n)).sum := by
    intro n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hF'_eq := zeta_logDerivCoeff_eq_roots hF' hex' hdeg' P' hP' t
    have hF'_eq' : (logDerivCoeffNat (k := k') (F := F') (t + 1) : ℂ) =
        (1 : ℂ) + (Nat.card k' : ℂ) ^ (t + 1) -
          ((P'c.roots.map (fun z => (z⁻¹) ^ (t + 1))).sum) := by
      simpa [P'c] using hF'_eq
    have hcoeffC : (logDerivCoeffNat (k := k') (F := F') (t + 1) : ℂ) =
        (logDerivCoeffNat (k := k) (F := F) (m * (t + 1)) : ℂ) := by
      exact_mod_cast hcoeff (t + 1) (Nat.succ_pos t)
    have hQ'C : (Nat.card k' : ℂ) = (Nat.card k : ℂ) ^ m := by
      rw [hQ', Nat.cast_pow]
    have hF_eq := zeta_logDerivCoeff_eq_roots hF hex hdeg P hP (m * (t + 1) - 1)
    have hmulpos : 0 < m * (t + 1) := Nat.mul_pos hmpos (Nat.succ_pos t)
    have hsub : m * (t + 1) - 1 + 1 = m * (t + 1) := Nat.sub_add_cancel hmulpos
    have hF_eq' : (logDerivCoeffNat (k := k) (F := F) (m * (t + 1)) : ℂ) =
        (1 : ℂ) + (Nat.card k : ℂ) ^ (m * (t + 1)) -
          ((Pc.roots.map (fun z => (z⁻¹) ^ (m * (t + 1)))).sum) := by
      simpa [Pc, hsub] using hF_eq
    calc
      ((P'c.roots.map (fun z => (z⁻¹) ^ (t + 1))).sum)
          = (1 : ℂ) + (Nat.card k' : ℂ) ^ (t + 1) -
              (logDerivCoeffNat (k := k') (F := F') (t + 1) : ℂ) := by
            rw [hF'_eq']; ring
      _ = (1 : ℂ) + (Nat.card k : ℂ) ^ (m * (t + 1)) -
              (logDerivCoeffNat (k := k) (F := F) (m * (t + 1)) : ℂ) := by
            rw [hcoeffC, hQ'C, ← pow_mul, mul_comm]
      _ = ((Pc.roots.map (fun z => (z⁻¹) ^ (m * (t + 1)))).sum) := by
            rw [hF_eq']; ring
      _ = ((Pc.roots.map (· ^ m)).map (fun z => (z⁻¹) ^ (t + 1))).sum := by
            congr 1
            rw [Multiset.map_map]
            apply Multiset.map_congr rfl
            intro z hz
            rw [Function.comp_apply]
            calc
              z⁻¹ ^ (m * (t + 1)) = ((z⁻¹) ^ m) ^ (t + 1) := by rw [← pow_mul]
              _ = ((z ^ m)⁻¹) ^ (t + 1) := by rw [inv_pow]
  have hroots_eq : P'c.roots = Pc.roots.map (· ^ m) :=
    multiset_eq_of_inv_pow_sum_eq hroots_ne_P' hroots_ne_t hroot_pow
  exact hroots_eq


/-- The numerator of the curve zeta function does not vanish at the principal pole `Q⁻¹`. -/
lemma eval_inv_ne_zero_of_curveZeta_eq
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ)) :
    P.eval ((Nat.card k : ℚ)⁻¹) ≠ 0 := by
  classical
  obtain ⟨P₀, hP₀, _, hP₀inv⟩ := exists_curveZetaSeries_rational hF hex
  have hPeq : P = P₀ := by
    let D : PowerSeries ℚ := zetaDenominator (Nat.card k : ℚ) (degreeIndex hF)
    have hD : PowerSeries.constantCoeff D = 1 := by
      dsimp [D]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zetaDenominator_def, (degreeIndex_pos hF).ne']
    have hDne : PowerSeries.constantCoeff D ≠ 0 := by rw [hD]; norm_num
    have hDinv : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel D hDne
    have hcancel : (P : PowerSeries ℚ) * D⁻¹ = (P₀ : PowerSeries ℚ) * D⁻¹ := by
      calc
        (P : PowerSeries ℚ) * D⁻¹
            = (curveZetaSeries k F * D) * D⁻¹ := by rw [hP]
        _ = curveZetaSeries k F * (D * D⁻¹) := by rw [mul_assoc]
        _ = curveZetaSeries k F := by
              rw [PowerSeries.mul_inv_cancel D hDne, mul_one]
        _ = (curveZetaSeries k F * D) * D⁻¹ := by
              rw [mul_assoc, PowerSeries.mul_inv_cancel D hDne, mul_one]
        _ = (P₀ : PowerSeries ℚ) * D⁻¹ := by rw [hP₀]
    have hPS : (P : PowerSeries ℚ) = (P₀ : PowerSeries ℚ) := by
      calc
        (P : PowerSeries ℚ) = (P : PowerSeries ℚ) * 1 := by rw [mul_one]
        _ = (P : PowerSeries ℚ) * (D⁻¹ * D) := by rw [hDinv]
        _ = ((P : PowerSeries ℚ) * D⁻¹) * D := by ring
        _ = ((P₀ : PowerSeries ℚ) * D⁻¹) * D := by rw [hcancel]
        _ = (P₀ : PowerSeries ℚ) * (D⁻¹ * D) := by ring
        _ = (P₀ : PowerSeries ℚ) := by rw [hDinv, mul_one]
    exact Polynomial.coe_injective ℚ hPS
  rwa [hPeq]

/-- **Boundary phase exclusion.** Under a finite constant extension of degree `m` with the
log-derivative coefficient compatibility `hcoeff`, no root `z` of the numerator of the curve zeta
function has normalized phase `((Q) * z)⁻¹` an `m`-th root of unity. -/
theorem phase_ne_one_of_constantExtension
    {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k] [Finite k'] [FiniteDimensional k k']
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : degreeIndex hF = 1)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hdeg' : degreeIndex (hF.of_constantCompositum_eq_top hcomp) = 1)
    (P P' : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (hP' : curveZetaSeries k' F' *
      (zetaDenominator (Nat.card k' : ℚ)
        (degreeIndex (hF.of_constantCompositum_eq_top hcomp)) : PowerSeries ℚ) =
          (P' : PowerSeries ℚ))
    (m : ℕ) (hm : Module.finrank k k' = m)
    (hcoeff : ∀ n : ℕ, 0 < n →
      logDerivCoeffNat (k := k') (F := F') n =
        logDerivCoeffNat (k := k) (F := F) (m * n))
    {z : ℂ} (hz : z ∈ (P.map (algebraMap ℚ ℂ)).roots) :
    ((Nat.card k : ℂ) * z)⁻¹ ^ m ≠ 1 := by
  classical
  intro hpow
  let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  let hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp
  have hmpos : 0 < m := by rw [← hm]; exact Module.finrank_pos
  have hQc : (Nat.card k : ℂ) ≠ 0 := by
    haveI : Nonempty k := inferInstance
    have hpos : 0 < Nat.card k := Nat.card_pos
    exact_mod_cast hpos.ne'
  have hcard' : Nat.card k' = Nat.card k ^ m := by
    rw [← hm, Module.natCard_eq_pow_finrank (K := k) (V := k')]
  have hQ'c : (Nat.card k : ℂ) ^ m = (Nat.card k' : ℂ) := by
    rw [hcard', Nat.cast_pow]
  have hPc0 : (P.map (algebraMap ℚ ℂ)).eval 0 ≠ 0 := by
    have hP0 : P.eval 0 = 1 := eval_zero_eq_one_of_curveZeta_rational hF hdeg P hP
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, hP0]
    norm_num
  have hPc_ne : P.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h; rw [h] at hPc0; simp at hPc0
  have hz_ne : z ≠ 0 := by
    intro hz0
    subst hz0
    have := (Polynomial.mem_roots hPc_ne).mp hz
    exact hPc0 (by simpa [Polynomial.IsRoot] using this)
  have hQzpow : ((Nat.card k : ℂ) * z) ^ m = 1 := by
    have h1 : (((Nat.card k : ℂ) * z) ^ m)⁻¹ = 1 := by
      rw [← inv_pow]
      exact hpow
    simpa using congrArg (fun u : ℂ => u⁻¹) h1
  have hzmul : (Nat.card k : ℂ) ^ m * z ^ m = 1 := by
    simpa [mul_pow] using hQzpow
  have hzm : z ^ m = (Nat.card k' : ℂ)⁻¹ := by
    rw [← hQ'c]
    exact eq_inv_of_mul_eq_one_right hzmul
  have hrootseq := roots_map_pow_eq_of_constantExtension hF hex hdeg hcomp hdeg'
    P P' hP hP' m hm hcoeff
  let P'c : Polynomial ℂ := P'.map (algebraMap ℚ ℂ)
  have hP'c_inv : P'c.eval ((Nat.card k' : ℂ)⁻¹) ≠ 0 := by
    have hP'inv : P'.eval ((Nat.card k' : ℚ)⁻¹) ≠ 0 :=
      eval_inv_ne_zero_of_curveZeta_eq hF' hex' P' hP'
    dsimp [P'c]
    have hx : (Nat.card k' : ℂ)⁻¹ =
        algebraMap ℚ ℂ ((Nat.card k' : ℚ)⁻¹) := by
      rw [map_inv₀, map_natCast]
    rw [hx, Polynomial.eval_map_apply]
    exact (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr hP'inv
  have hP'c_ne : P'c ≠ 0 := by
    intro h
    rw [h] at hP'c_inv
    simp at hP'c_inv
  have hzpow_mem : z ^ m ∈ P'c.roots := by
    change z ^ m ∈ (P'.map (algebraMap ℚ ℂ)).roots
    rw [hrootseq]
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  have hzpow_eval0 : P'c.eval (z ^ m) = 0 := by
    have := (Polynomial.mem_roots hP'c_ne).mp hzpow_mem
    simpa [Polynomial.IsRoot] using this
  rw [hzm] at hzpow_eval0
  exact hP'c_inv hzpow_eval0

/-- **Unconditional boundary phase exclusion.** For a function field over a finite exact constant
field with degree index one, no reciprocal root of the numerator has normalized phase a root of
unity of any order. -/
theorem phase_ne_one_of_root
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (m : ℕ) (hm : 0 < m)
    {z : ℂ} (hz : z ∈ (P.map (algebraMap ℚ ℂ)).roots) :
    ((Nat.card k : ℂ) * z)⁻¹ ^ m ≠ 1 := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨F', k', hfin, hrank, htop⟩ :=
    exists_constantExtension_degree (k := k) (F := F) m
  haveI : FiniteDimensional k k' := hfin
  haveI : Finite k' := Module.finite_of_finite k
  let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top htop
  let hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex htop
  have hdeg' : degreeIndex hF' = 1 :=
    degreeIndex_eq_one_of_constantCompositum_eq_top hF hex htop hdeg
  obtain ⟨P', hP', _, _⟩ := exists_curveZetaSeries_rational hF' hex'
  have hcoeff : ∀ n : ℕ, 0 < n →
      logDerivCoeffNat (k := k') (F := F') n =
        logDerivCoeffNat (k := k) (F := F) (m * n) :=
    logDerivCoeffNat_constantExtension_all hF hex htop m hrank
  exact phase_ne_one_of_constantExtension hF hex hdeg htop hdeg' P P' hP hP'
    m hrank hcoeff hz

/-- **Phase exclusion in the form used by Z03b/Z04a.** Every positive root-of-unity order is
excluded for the normalized reciprocal roots of the numerator. -/
theorem phase_exclusion
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (r : ℕ) (hr : 0 < r) :
    ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots,
      ((Nat.card k : ℂ) * z)⁻¹ ^ r ≠ 1 :=
  fun _ hz => phase_ne_one_of_root hF hex hdeg P hP r hr hz

/-- The positive boundary point `Q⁻¹` is not a root of the numerator. -/
theorem root_ne_inv_of_curveZeta
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ)) :
    (Nat.card k : ℂ)⁻¹ ∉ (P.map (algebraMap ℚ ℂ)).roots := by
  intro hz
  have hne := phase_ne_one_of_root hF hex hdeg P hP 1 (by norm_num) hz
  apply hne
  have hQ : (Nat.card k : ℂ) ≠ 0 := by
    haveI : Nonempty k := inferInstance
    exact_mod_cast (Nat.card_pos (α := k)).ne'
  field_simp [hQ]

/-- The negative boundary point `-Q⁻¹` is not a root of the numerator; this is excluded after
a quadratic constant extension, where its normalized phase has order two. -/
theorem root_ne_neg_inv_of_curveZeta
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ)) :
    (-(Nat.card k : ℂ)⁻¹) ∉ (P.map (algebraMap ℚ ℂ)).roots := by
  intro hz
  have hne := phase_ne_one_of_root hF hex hdeg P hP 2 (by norm_num) hz
  apply hne
  have hQ : (Nat.card k : ℂ) ≠ 0 := by
    haveI : Nonempty k := inferInstance
    exact_mod_cast (Nat.card_pos (α := k)).ne'
  field_simp [hQ]

/-- **Z02b-3.** No real root of the numerator lies on the boundary circle `‖z‖ = Q⁻¹`.
A real point of modulus `Q⁻¹` is `±Q⁻¹`; the positive point is the pole of order one and the
negative point has normalized phase `-1`, excluded by the quadratic constant extension. -/
theorem norm_ne_inv_of_real_root
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    {z : ℂ} (hz : z ∈ (P.map (algebraMap ℚ ℂ)).roots) (hreal : z.im = 0) :
    ‖z‖ ≠ (Nat.card k : ℝ)⁻¹ := by
  intro hnorm
  have hQpos : (0 : ℝ) < (Nat.card k : ℝ) := by
    haveI : Nonempty k := inferInstance
    exact_mod_cast Nat.card_pos (α := k)
  have hre : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have hnorm_abs : |z.re| = (Nat.card k : ℝ)⁻¹ := by
    have h1 : ‖z‖ = |z.re| := by
      rw [hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [← h1, hnorm]
  have habs : z.re = (Nat.card k : ℝ)⁻¹ ∨ z.re = -(Nat.card k : ℝ)⁻¹ :=
    (abs_eq (a := z.re) (inv_nonneg.mpr hQpos.le)).mp hnorm_abs
  rcases habs with hpos | hneg
  · have hz_eq : z = (Nat.card k : ℂ)⁻¹ := by
      rw [hre, hpos]
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hz_eq] at hz
    exact root_ne_inv_of_curveZeta hF hex hdeg P hP hz
  · have hz_eq : z = -(Nat.card k : ℂ)⁻¹ := by
      rw [hre, hneg]
      rw [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hz_eq] at hz
    exact root_ne_neg_inv_of_curveZeta hF hex hdeg P hP hz

end CarlitzAxSchanuel.Chebotarev
