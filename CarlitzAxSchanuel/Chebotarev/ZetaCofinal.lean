module

public import CarlitzAxSchanuel.Chebotarev.ZetaSpectral
public import CarlitzAxSchanuel.Chebotarev.ZetaPointCount

@[expose] public section

/-! # Cofinal rational-point counts from the zeta spectral average (Z04a)

For a function field `F/k` over a finite exact constant field `k` of degree index one,
`exists_cofinal_logDerivCoeff_ge_half` gives arbitrarily large `N ≡ 1 mod r` with
`logDerivCoeffNat N ≥ |k|^N / 2`. For every constant extension `F' = F · k'` of degree `N`,
Z02a-1b identifies `logDerivCoeffNat N` with the number of degree-one places of `F'` over `k'`,
so the same cofinal degrees yield at least `|k|^N / 2` rational places. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology

theorem exists_cofinal_rationalPlaces_ge_half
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
    ∃ j ≥ j₀, ∀ (k' F' : Type*) [Field k'] [Finite k'] [Algebra k k']
      [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k k' F'] [IsScalarTower k F F'] [Normal k k']
      (_hcomp : TauCeti.constantCompositum F k' F' = ⊤),
      Module.finrank k k' = 1 + r * j →
      ((Nat.card k : ℝ) ^ (1 + r * j)) / 2 ≤
        (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ) := by
  obtain ⟨j, hj, hbound⟩ :=
    exists_cofinal_logDerivCoeff_ge_half hF hex hdeg P hP r hr hphase j₀
  refine ⟨j, hj, ?_⟩
  intro k' F' _ _ _ _ _ _ _ _ _ _ hcomp hfin
  have hcard := ncard_rationalPlaces_eq_logDerivCoeffNat hF hex hcomp (1 + r * j) hfin
  rw [hcard]
  exact hbound

end CarlitzAxSchanuel.Chebotarev
