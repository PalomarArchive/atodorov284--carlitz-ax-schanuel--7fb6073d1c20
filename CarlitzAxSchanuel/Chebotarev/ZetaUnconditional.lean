module

public import CarlitzAxSchanuel.Chebotarev.ZetaCofinal
public import CarlitzAxSchanuel.Chebotarev.ZetaShift
public import CarlitzAxSchanuel.Chebotarev.ZetaBoundaryExclusion

@[expose] public section

/-! # Unconditional zeta spectral bounds after Z02b phase exclusion

`ZetaBoundaryExclusion.phase_ne_one_of_root` removes the phase hypothesis from the Z03b/Z04a
spectral bounds. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology

theorem exists_cofinal_logDerivCoeff_ge_half_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ((Nat.card k : ℝ) ^ (1 + r * j)) / 2 ≤
      (logDerivCoeffNat (k := k) (F := F) (1 + r * j) : ℝ) :=
  exists_cofinal_logDerivCoeff_ge_half hF hex hdeg P hP r hr
    (fun _z hz => phase_ne_one_of_root hF hex hdeg P hP r hr hz) j₀

theorem exists_cofinal_rationalPlaces_ge_half_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∀ (k' F' : Type*) [Field k'] [Finite k'] [Algebra k k']
      [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k k' F'] [IsScalarTower k F F'] [Normal k k']
      (_hcomp : TauCeti.constantCompositum F k' F' = ⊤),
      Module.finrank k k' = 1 + r * j →
      ((Nat.card k : ℝ) ^ (1 + r * j)) / 2 ≤
        (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ) :=
  exists_cofinal_rationalPlaces_ge_half hF hex hdeg P hP r hr
    (fun _z hz => phase_ne_one_of_root hF hex hdeg P hP r hr hz) j₀

theorem exists_cofinal_logDerivCoeff_ge_half_shift_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (a₀ : ℕ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ((Nat.card k : ℝ) ^ (a₀ + r * j)) / 2 ≤
      (logDerivCoeffNat (k := k) (F := F) (a₀ + r * j) : ℝ) :=
  exists_cofinal_logDerivCoeff_ge_half_shift hF hex hdeg P hP a₀ ha₀ r hr
    (fun _z hz => phase_ne_one_of_root hF hex hdeg P hP r hr hz) j₀

theorem exists_cofinal_rationalPlaces_ge_half_shift_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (a₀ : ℕ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∀ (k' F' : Type*) [Field k'] [Finite k'] [Algebra k k']
      [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k k' F'] [IsScalarTower k F F'] [Normal k k']
      (_hcomp : TauCeti.constantCompositum F k' F' = ⊤),
      Module.finrank k k' = a₀ + r * j →
      ((Nat.card k : ℝ) ^ (a₀ + r * j)) / 2 ≤
        (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ) :=
  exists_cofinal_rationalPlaces_ge_half_shift hF hex hdeg P hP a₀ ha₀ r hr
    (fun _z hz => phase_ne_one_of_root hF hex hdeg P hP r hr hz) j₀

end CarlitzAxSchanuel.Chebotarev
