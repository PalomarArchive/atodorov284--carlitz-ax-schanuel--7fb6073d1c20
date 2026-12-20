module

public import CarlitzAxSchanuel.Chebotarev.ZetaBoundaryExclusion
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # The degree index over a finite exact constant field is one

F. K. Schmidt's pole argument: if the degree index `δ` of a function field `F / k` over a
finite exact constant field were larger than one, then passing to a constant extension of
degree `δ` gives the power-series identity `Z_{F'}(X^δ) = Z_F(X)^δ`. The left side has a
simple pole at `X = 1`, while the right side has a pole of order `δ`, a contradiction. -/

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry Polynomial PowerSeries

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The degree index divides the degree of every place. -/
theorem degreeIndex_dvd_place_degree
    (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k F) :
    degreeIndex hF ∣ P.degree := by
  apply (exists_degree_iff_degreeIndex_dvd hF P.degree).mp
  exact ⟨WeilDivisor.ofPoint P, Divisor.degree_ofPoint P⟩

/-- The logarithmic-derivative coefficients vanish in degrees not divisible by the degree
index. -/
theorem logDerivCoeffNat_eq_zero_of_not_dvd_degreeIndex
    (hF : TauCeti.IsFunctionField k F) [Finite k] {n : ℕ}
    (hnot : ¬ degreeIndex hF ∣ n) :
    logDerivCoeffNat (k := k) (F := F) n = 0 := by
  classical
  unfold logDerivCoeffNat placeCount
  rw [Finset.sum_eq_zero]
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hzero : {P : TauCeti.Place k F | P.degree = d}.ncard = 0 := by
    have hempty : {P : TauCeti.Place k F | P.degree = d} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hP
      have hδd : degreeIndex hF ∣ d := by
        have := degreeIndex_dvd_place_degree hF P
        simpa [hP] using this
      exact hnot (dvd_trans hδd hdn)
    simp [hempty]
  simp [hzero]

/-- Substitution of `X^d` into the Euler logarithmic derivative of a constant extension of
degree `d = degreeIndex hF` recovers the Euler logarithmic derivative of `F`. -/
theorem eulerLogDeriv_subst_X_pow
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k'] [FiniteDimensional k k']
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hfin : Module.finrank k k' = degreeIndex hF) :
    PowerSeries.subst (PowerSeries.X ^ degreeIndex hF : PowerSeries ℚ)
        (eulerLogDeriv (k := k') (F := F')) =
      eulerLogDeriv (k := k) (F := F) := by
  classical
  haveI : NeZero (degreeIndex hF) := ⟨Nat.pos_iff_ne_zero.mp (degreeIndex_pos hF)⟩
  ext n
  rw [PowerSeries.coeff_subst_X_pow (Nat.pos_iff_ne_zero.mp (degreeIndex_pos hF))
    (eulerLogDeriv (k := k') (F := F')) n, coeff_eulerLogDeriv]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff_eulerLogDeriv, logDerivCoeffNat]
  · by_cases hdvd : degreeIndex hF ∣ n
    · rw [ite_eq_left hdvd]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      let q := n / degreeIndex hF
      have hq : 0 < q :=
        Nat.div_pos (Nat.le_of_dvd hn hdvd) (degreeIndex_pos hF)
      have hmul : degreeIndex hF * q = n := Nat.mul_div_cancel' hdvd
      have hlog := logDerivCoeffNat_constantExtension_all (k := k) (F := F)
        (k' := k') (F' := F') hF hex hcomp (degreeIndex hF) hfin q hq
      rw [hmul] at hlog
      simp only [coeff_eulerLogDeriv]
      exact_mod_cast hlog
    · rw [ite_eq_right hdvd]
      simp only [coeff_eulerLogDeriv]
      rw [logDerivCoeffNat_eq_zero_of_not_dvd_degreeIndex hF hdvd]
      simp


/-- A formal power series `w` with `X * w' = w * L` and `L(0) = 0` is determined by its
constant coefficient. -/
lemma eq_zero_of_X_mul_derivative_eq_mul
    {w L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw : PowerSeries.X * PowerSeries.derivative w = w * L) :
    w = 0 := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
      · have h := congrArg (fun f : PowerSeries ℚ => PowerSeries.coeff (m + 1) f) hw
        have hleft : PowerSeries.coeff (m + 1)
            (PowerSeries.X * PowerSeries.derivative w) =
            ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) w := by
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          push_cast
          ring
        have hright : PowerSeries.coeff (m + 1) (w * L) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hj : p.2 = 0
          · rw [hj, PowerSeries.coeff_zero_eq_constantCoeff_apply, hL, mul_zero]
          · have hi : p.1 < m + 1 := by omega
            rw [ih p.1 hi, zero_mul]
        rw [hleft, hright] at h
        have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp h).resolve_left hm
  apply PowerSeries.ext
  intro n
  exact hcoeff n

lemma eq_of_X_mul_derivative_eq_mul
    {u v L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0)
    (hu0 : PowerSeries.constantCoeff u = 1)
    (hv0 : PowerSeries.constantCoeff v = 1)
    (hu : PowerSeries.X * PowerSeries.derivative u = u * L)
    (hv : PowerSeries.X * PowerSeries.derivative v = v * L) :
    u = v := by
  have hsub : PowerSeries.X * PowerSeries.derivative (u - v) = (u - v) * L := by
    rw [map_sub, mul_sub, sub_mul, hu, hv]
  have h0 : PowerSeries.constantCoeff (u - v) = 0 := by
    rw [map_sub, hu0, hv0, sub_self]
  have hz := eq_zero_of_X_mul_derivative_eq_mul hL h0 hsub
  exact sub_eq_zero.mp hz


/-- **Power-series base-change identity.** For a constant extension of degree equal to the
degree index `δ`, substituting `X^δ` in the zeta series of the extension gives the `δ`-th
power of the original zeta series. -/
theorem curveZetaSeries_constantExtension_subst
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k'] [FiniteDimensional k k']
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hfin : Module.finrank k k' = degreeIndex hF) :
    PowerSeries.subst (PowerSeries.X ^ degreeIndex hF : PowerSeries ℚ)
        (curveZetaSeries k' F') =
      (curveZetaSeries k F) ^ degreeIndex hF := by
  classical
  let δ := degreeIndex hF
  have hδpos : 0 < δ := degreeIndex_pos hF
  have hδne : δ ≠ 0 := Nat.pos_iff_ne_zero.mp hδpos
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ δ : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow hδne
  have hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hLsubst := eulerLogDeriv_subst_X_pow hF hex hcomp hfin
  let Z := curveZetaSeries k F
  let Z' := curveZetaSeries k' F'
  let L := eulerLogDeriv (k := k) (F := F)
  have hZeq := X_mul_derivative_zetaSeries_eq (k := k) (F := F) hF
  have hZ'eq := X_mul_derivative_zetaSeries_eq (k := k') (F := F') hF'
  -- Equation for the substituted extension series.
  have hu : PowerSeries.X * PowerSeries.derivative
        (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z') =
      PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' * (PowerSeries.C (δ : ℚ) * L) := by
    have hsub0 := congrArg (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)) hZ'eq
    have hsub : (PowerSeries.X ^ δ : PowerSeries ℚ) *
          PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) (PowerSeries.derivative Z') =
        PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' *
          PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)
            (eulerLogDeriv (k := k') (F := F')) := by
      simpa only [PowerSeries.subst_mul hs, PowerSeries.subst_X hs] using hsub0
    have hLsubst' : PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)
        (eulerLogDeriv (k := k') (F := F')) = L := by
      simpa [L, δ] using hLsubst
    rw [hLsubst'] at hsub
    have hder := PowerSeries.derivative_subst (f := Z') (g := (PowerSeries.X ^ δ : PowerSeries ℚ)) hs
    have hda : PowerSeries.derivative (PowerSeries.X ^ δ : PowerSeries ℚ) =
        PowerSeries.C (δ : ℚ) * PowerSeries.X ^ (δ - 1) := by
      simp
    have hpow : (PowerSeries.X : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (δ - 1) = (PowerSeries.X : PowerSeries ℚ) ^ δ := by
      simpa [mul_comm] using pow_sub_one_mul hδne (PowerSeries.X : PowerSeries ℚ)
    calc
      PowerSeries.X * PowerSeries.derivative
            (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z')
          = PowerSeries.X * (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)
                (PowerSeries.derivative Z') * (PowerSeries.C (δ : ℚ) * PowerSeries.X ^ (δ - 1))) := by
              rw [hder, hda]
      _ = (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) (PowerSeries.derivative Z') *
              (PowerSeries.X * PowerSeries.X ^ (δ - 1))) * PowerSeries.C (δ : ℚ) := by ring
      _ = (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) (PowerSeries.derivative Z') *
              PowerSeries.X ^ δ) * PowerSeries.C (δ : ℚ) := by rw [hpow]
      _ = ((PowerSeries.X ^ δ) * PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)
              (PowerSeries.derivative Z')) * PowerSeries.C (δ : ℚ) := by ring
      _ = (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' * L) * PowerSeries.C (δ : ℚ) := by rw [hsub]
      _ = PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' * (PowerSeries.C (δ : ℚ) * L) := by ring
  -- Equation for the power of the original series.
  have hv : PowerSeries.X * PowerSeries.derivative (Z ^ δ) =
      Z ^ δ * (PowerSeries.C (δ : ℚ) * L) := by
    rw [PowerSeries.derivative_pow]
    have hpow : Z ^ (δ - 1) * Z = Z ^ δ := pow_sub_one_mul hδne Z
    calc
      PowerSeries.X * (((δ : ℕ) : PowerSeries ℚ) * Z ^ (δ - 1) * PowerSeries.derivative Z)
          = ((δ : ℕ) : PowerSeries ℚ) * (Z ^ (δ - 1) * (PowerSeries.X * PowerSeries.derivative Z)) := by
              ring
      _ = ((δ : ℕ) : PowerSeries ℚ) * (Z ^ (δ - 1) * (Z * L)) := by rw [hZeq]
      _ = ((δ : ℕ) : PowerSeries ℚ) * ((Z ^ (δ - 1) * Z) * L) := by ring
      _ = ((δ : ℕ) : PowerSeries ℚ) * (Z ^ δ * L) := by rw [hpow]
      _ = Z ^ δ * (PowerSeries.C (δ : ℚ) * L) := by simp; ring
  have hu0 : PowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z') = 1 := by
    rw [PowerSeries.constantCoeff_subst_X_pow hδne, constantCoeff_curveZetaSeries hF']
    simp
  have hv0 : PowerSeries.constantCoeff (Z ^ δ) = 1 := by
    rw [map_pow, constantCoeff_curveZetaSeries hF, one_pow]
  have hL0 : PowerSeries.constantCoeff (PowerSeries.C (δ : ℚ) * L) = 0 := by
    rw [map_mul, constantCoeff_C]
    change (δ : ℚ) * PowerSeries.constantCoeff (eulerLogDeriv (k := k) (F := F)) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerLogDeriv]
    simp [logDerivCoeffNat]
  change PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' = Z ^ δ
  exact eq_of_X_mul_derivative_eq_mul hL0 hu0 hv0 hu hv


/-- Substituting `X^d` into a coerced polynomial equals the coercion of its polynomial
composition with `X^d`. -/
lemma subst_X_pow_coe {d : ℕ} (hd : d ≠ 0) (p : Polynomial ℚ) :
    PowerSeries.subst (PowerSeries.X ^ d : PowerSeries ℚ) (p : PowerSeries ℚ) =
      ((p.comp (Polynomial.X ^ d) : Polynomial ℚ) : PowerSeries ℚ) := by
  rw [PowerSeries.subst_coe (PowerSeries.HasSubst.X_pow hd)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, Polynomial.add_comp, Polynomial.coe_add, hp, hq]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.monomial_comp]
      simp [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, PowerSeries.C_eq_algebraMap]


/-- Composition of the zeta denominator with `X^d`. -/
lemma zetaDenominator_comp_X_pow (Q : ℚ) (d e : ℕ) :
    (zetaDenominator Q e).comp (Polynomial.X ^ d) =
      (1 - Polynomial.X ^ (d * e)) *
        (1 - (Polynomial.C Q * Polynomial.X ^ d) ^ e) := by
  rw [zetaDenominator_def]
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp,
    Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, pow_mul]

/-- **F. K. Schmidt's degree-index theorem**: over a finite exact constant field, the degree
index of a function field is one. -/
theorem degreeIndex_eq_one_of_isIntegrallyClosedIn
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k] :
    degreeIndex hF = 1 := by
  classical
  let δ := degreeIndex hF
  have hδpos : 0 < δ := degreeIndex_pos hF
  by_contra hδne1
  have hδge2 : 2 ≤ δ := by omega
  haveI : NeZero δ := ⟨Nat.pos_iff_ne_zero.mp hδpos⟩
  obtain ⟨F', k', hfin', hrank', htop'⟩ :=
    exists_constantExtension_degree (k := k) (F := F) δ
  haveI : Finite k' := Module.finite_of_finite k
  have hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top htop'
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex htop'
  -- Cardinalities of the constant fields.
  have hcardQ' : Nat.card k' = Nat.card k ^ δ := by
    haveI : Fintype k := Fintype.ofFinite k
    haveI : Fintype k' := Fintype.ofFinite k'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rw [Module.card_eq_pow_finrank (K := k) (V := k'), hrank']
  -- Rational representations of the zeta series before and after base change.
  obtain ⟨P, hP, hP1, hPinv⟩ := exists_curveZetaSeries_rational hF hex
  obtain ⟨P', hP', hP'1, hP'inv⟩ := exists_curveZetaSeries_rational hF' hex'
  let Z : PowerSeries ℚ := curveZetaSeries k F
  let Z' : PowerSeries ℚ := curveZetaSeries k' F'
  let Q : ℚ := (Nat.card k : ℚ)
  let Q' : ℚ := (Nat.card k' : ℚ)
  let δ' := degreeIndex hF'
  have hδ'pos : 0 < δ' := degreeIndex_pos hF'
  let D : Polynomial ℚ := zetaDenominator Q δ
  let D' : Polynomial ℚ := zetaDenominator Q' δ'
  have hPδ : Z * (D : PowerSeries ℚ) = (P : PowerSeries ℚ) := by
    simpa [Z, D, Q, δ] using hP
  have hP'δ : Z' * (D' : PowerSeries ℚ) = (P' : PowerSeries ℚ) := by
    simpa [Z', D', Q', δ'] using hP'
  -- The base-change power-series identity.
  have hsubZ : PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ) Z' = Z ^ δ := by
    have h := curveZetaSeries_constantExtension_subst (k := k) (F := F)
      (k' := k') (F' := F') hF hex htop' (by simpa [δ] using hrank')
    simpa [Z, Z', δ] using h
  have hδne : δ ≠ 0 := Nat.pos_iff_ne_zero.mp hδpos
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ δ : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow hδne
  let Dc : Polynomial ℚ := D'.comp (Polynomial.X ^ δ)
  let Pc : Polynomial ℚ := P'.comp (Polynomial.X ^ δ)
  have hPpow : Z ^ δ * ((D ^ δ : Polynomial ℚ) : PowerSeries ℚ) =
      ((P ^ δ : Polynomial ℚ) : PowerSeries ℚ) := by
    have h := congrArg (fun f : PowerSeries ℚ => f ^ δ) hPδ
    rw [mul_pow] at h
    rw [← Polynomial.coe_pow, ← Polynomial.coe_pow] at h
    exact h
  have hP'sub : Z ^ δ * (Dc : PowerSeries ℚ) = (Pc : PowerSeries ℚ) := by
    have h := congrArg (PowerSeries.subst (PowerSeries.X ^ δ : PowerSeries ℚ)) hP'δ
    rw [PowerSeries.subst_mul hs] at h
    rw [subst_X_pow_coe hδne D', subst_X_pow_coe hδne P'] at h
    simpa [Z', Z, Dc, Pc, hsubZ] using h
  -- Eliminate `Z^δ` to obtain a polynomial identity.
  have hprod : Pc * D ^ δ = P ^ δ * Dc := by
    apply Polynomial.coe_injective ℚ
    rw [Polynomial.coe_mul, Polynomial.coe_mul]
    have h1 := congrArg (fun f : PowerSeries ℚ =>
      f * ((D ^ δ : Polynomial ℚ) : PowerSeries ℚ)) hP'sub
    have h2 := congrArg (fun f : PowerSeries ℚ => f * (Dc : PowerSeries ℚ)) hPpow
    have hleft : (Z ^ δ * (Dc : PowerSeries ℚ)) *
          ((D ^ δ : Polynomial ℚ) : PowerSeries ℚ) =
        (Z ^ δ * ((D ^ δ : Polynomial ℚ) : PowerSeries ℚ)) * (Dc : PowerSeries ℚ) := by
      ring
    exact h1.symm.trans (hleft.trans h2)
  -- Factor the common divisor `1 - X^δ` and evaluate at one.
  let Y : Polynomial ℚ := Polynomial.X ^ δ
  let S : Polynomial ℚ := 1 - (Polynomial.C Q * Polynomial.X) ^ δ
  let T : Polynomial ℚ := ∑ i ∈ Finset.range δ', Y ^ i
  let Sc : Polynomial ℚ := 1 - (Polynomial.C Q' * Polynomial.X ^ δ) ^ δ'
  have hD : D = (1 - Y) * S := by
    simp [D, Y, S, zetaDenominator_def]
  have hgeom : (1 - Y) * T = 1 - Polynomial.X ^ (δ * δ') := by
    rw [mul_comm]
    have h := geom_sum_mul_neg Y δ'
    simpa [T, Y, pow_mul] using h
  have hDc : Dc = (1 - Y) * T * Sc := by
    simp only [Dc, D', zetaDenominator_comp_X_pow, Sc, Y, hgeom]
  have hYne : (1 - Y : Polynomial ℚ) ≠ 0 := by
    intro h
    have hY1 : Y = 1 := (sub_eq_zero.mp h).symm
    have hdeg := congrArg Polynomial.natDegree hY1
    simp [Y, hδne] at hdeg
  have hmain : Pc * (1 - Y) ^ δ * S ^ δ = P ^ δ * ((1 - Y) * T * Sc) := by
    have h := hprod
    rw [hD, hDc] at h
    simpa [mul_pow, mul_assoc, mul_comm, mul_left_comm] using h
  have hpowY : (1 - Y) ^ δ = (1 - Y) * (1 - Y) ^ (δ - 1) := by
    have hδ1 : δ - 1 + 1 = δ := Nat.sub_add_cancel (Nat.succ_le_of_lt hδpos)
    calc
      (1 - Y) ^ δ = (1 - Y) ^ ((δ - 1) + 1) := by
        exact congrArg (fun n => (1 - Y) ^ n) hδ1.symm
      _ = (1 - Y) ^ (δ - 1) * (1 - Y) := pow_succ _ _
      _ = (1 - Y) * (1 - Y) ^ (δ - 1) := mul_comm _ _
  have hcancel : Pc * (1 - Y) ^ (δ - 1) * S ^ δ = P ^ δ * (T * Sc) := by
    have h := hmain
    rw [hpowY] at h
    have h' : (1 - Y) * (Pc * (1 - Y) ^ (δ - 1) * S ^ δ) =
        (1 - Y) * (P ^ δ * (T * Sc)) := by
      calc
        (1 - Y) * (Pc * (1 - Y) ^ (δ - 1) * S ^ δ)
            = Pc * ((1 - Y) * (1 - Y) ^ (δ - 1)) * S ^ δ := by ring
        _ = P ^ δ * ((1 - Y) * T * Sc) := h
        _ = (1 - Y) * (P ^ δ * (T * Sc)) := by ring
    exact mul_left_cancel₀ hYne h'
  -- Evaluate at `X = 1`.
  have hQle1 : (1 : ℚ) < Q' := by
    dsimp [Q']
    exact_mod_cast Finite.one_lt_card (α := k')
  have hQpowne : (1 : ℚ) - Q' ^ δ' ≠ 0 := by
    have hgt : (1 : ℚ) < Q' ^ δ' :=
      one_lt_pow₀ hQle1 (n := δ') (Nat.pos_iff_ne_zero.mp hδ'pos)
    exact sub_ne_zero.mpr (ne_of_lt hgt)
  have hT1 : T.eval 1 = (δ' : ℚ) := by
    change (Polynomial.evalRingHom (1 : ℚ)) T = _
    simp only [T, map_sum]
    simp [Y]
  have hSc1 : Sc.eval 1 = 1 - Q' ^ δ' := by
    simp [Sc]
  have hdm1 : δ - 1 ≠ 0 := by omega
  have heval := congrArg (Polynomial.eval (1 : ℚ)) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, hT1, hSc1] at heval
  have hzeroY : (1 - Y).eval 1 = 0 := by simp [Y]
  have hPval : P.eval 1 ^ δ ≠ 0 := pow_ne_zero δ hP1
  have hδ'cast : (δ' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hδ'pos)
  rw [hzeroY, zero_pow hdm1] at heval
  simp only [mul_zero, zero_mul] at heval
  have hrhs : P.eval 1 ^ δ * ((δ' : ℚ) * (1 - Q' ^ δ')) ≠ 0 :=
    mul_ne_zero hPval (mul_ne_zero hδ'cast hQpowne)
  exact hrhs heval.symm


/-- The degree index is one whenever the base field is algebraically closed in the function
field. -/
theorem degreeIndex_eq_one_of_algebraicClosure_eq_bot
    (hF : TauCeti.IsFunctionField k F) [Finite k]
    (hbot : algebraicClosure k F = ⊥) :
    degreeIndex hF = 1 := by
  apply degreeIndex_eq_one_of_isIntegrallyClosedIn hF
  rw [TauCeti.isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one, hbot]
  exact IntermediateField.finrank_bot

end CarlitzAxSchanuel.Chebotarev
