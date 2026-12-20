module

public import CarlitzAxSchanuel.Chebotarev.ZetaPointCount

/-! # Constant-base-change compatibility of the curve zeta function -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry PowerSeries

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Constant-base-change compatibility.** If `F' = F · k'` is a finite constant extension of
degree `m`, and `F'' = F' · k''` further extends the constants by degree `r`, then the `r`-th
Euler logarithmic derivative coefficient of `F' / k'` equals the `(mr)`-th coefficient of
`F / k`: rational points over the composite constant field `k''` are the same whether counted
from `F` or from `F'`. -/
theorem logDerivCoeffNat_constantExtension
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    {k' F' : Type*} [Field k'] [Finite k'] [Algebra k k']
    [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    {k'' F'' : Type*} [Field k''] [Finite k''] [Algebra k' k''] [Algebra k k'']
    [Field F''] [Algebra k'' F''] [Algebra k' F''] [Algebra F' F''] [Algebra F F''] [Algebra k F'']
    [IsScalarTower k k' k''] [IsScalarTower k' k'' F''] [IsScalarTower k k'' F'']
    [IsScalarTower F F' F''] [IsScalarTower k F F''] [IsScalarTower k' F' F'']
    (hcomp : constantCompositum F k' F' = ⊤)
    (hcomp' : constantCompositum F' k'' F'' = ⊤)
    (m r : ℕ) (hfin : Module.finrank k k' = m) (hfin' : Module.finrank k' k'' = r) :
    logDerivCoeffNat (k := k') (F := F') r =
      logDerivCoeffNat (k := k) (F := F) (m * r) := by
  classical
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : FiniteDimensional k' k'' := Module.Finite.of_finite
  have : FiniteDimensional k k'' := Module.Finite.of_finite
  have hcomp'' : constantCompositum F k'' F'' = ⊤ :=
    constantCompositum_tower_eq_top hcomp hcomp'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp
  have hmul : Module.finrank k k'' = m * r := by
    rw [← Module.finrank_mul_finrank k k' k'', hfin, hfin']
  have h1 := ncard_rationalPlaces_eq_logDerivCoeffNat hF' hex' hcomp' r hfin'
  have h2 := ncard_rationalPlaces_eq_logDerivCoeffNat hF hex hcomp'' (m * r) hmul
  exact h1.symm.trans h2

end CarlitzAxSchanuel.Chebotarev
